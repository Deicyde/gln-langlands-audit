#!/usr/bin/env python3
"""Replay the refutation on the contributor's exact Lean and Mathlib versions."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent.parent
WORK = ROOT / ".lake" / "native-draft"
REV = "4eec9b3599e94f916f5cff2c8b8bdbcb3af16cad"
BASE = f"https://raw.githubusercontent.com/bwangpj/formal-conjectures/{REV}/"
FC = "FormalConjecturesForMathlib/NumberTheory/"
MODULES = [
    "AutomorphicForm/BorelJacquet/LieDeriv",
    "AutomorphicForm/BorelJacquet/CenterAction",
    "AutomorphicForm/BorelJacquet/Subgroups",
    "AutomorphicForm/BorelJacquet",
    "Hecke/HeckePair", "Hecke/GeneralLinearGroup", "Hecke/Satake", "Hecke/AdelicAction",
    "AutomorphicForm/Eigenform", "AutomorphicForm/Algebraic",
]
AUDIT = [
    "ConstantWeight", "ArchCenter", "CentralHecke", "AdeleCenter", "Normalization",
    "DraftStatement", "VermaModel", "VermaNonzero", "Counterexample",
]


def download(path):
    dst = WORK / path
    dst.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                    "--retry", "3", BASE + path, "-o", dst], check=True)
    return dst


def literal(source):
    # Preserve the actual quantifiers and the local instance. Replace the
    # declaration by the negation of its type, never import its proof.
    preamble = source[source.index("namespace SymmetricPowerFunctoriality"):
                      source.index("/-- **Symmetric power functoriality**")]
    prefix = "theorem symmetric_power_functoriality "
    raw = source.split(prefix, 1)[1].split(" := by\n  sorry", 1)[0]
    binders, conclusion = raw.split(" :\n", 1)
    return ("module\npublic import Counterexample\n@[expose] public section\n"
            + preamble + "theorem literal_refutation : ¬ (∀ " + binders + ",\n"
            + conclusion + ") :=\n  GlnChallenge.Draft.not_original\n"
            + "#print axioms literal_refutation\nend SymmetricPowerFunctoriality\nend\n")


def prepare():
    WORK.mkdir(parents=True, exist_ok=True)
    for file in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]:
        download(file)
    for mod in MODULES:
        download(FC + mod + ".lean")
    for mod in AUDIT:
        shutil.copyfile(ROOT / (mod + ".lean"), WORK / (mod + ".lean"))
    source = download("FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean")
    extracted = literal(source.read_text())
    if extracted != (ROOT / "verification" / "Literal.lean").read_text():
        raise SystemExit("The extracted statement differs from the checked fixture.")
    (WORK / "Literal.lean").write_text(extracted)
    return [FC + mod for mod in MODULES] + AUDIT + ["Literal"]


def verify(modules):
    imports = set()
    for mod in modules:
        text = (WORK / (mod + ".lean")).read_text()
        imports.update(re.findall(r"^(?:public )?import (Mathlib\.[^\s]+)", text, re.M))
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)],
                   cwd=WORK, env=env, check=True)
    build = WORK / "build"
    paths = [build] + [p / ".lake/build/lib/lean" for p in
                       sorted((WORK / ".lake/packages").iterdir()) if p.is_dir()]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    for mod in modules:
        out = build / (mod + ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        print("Checking", mod, flush=True)
        proc = subprocess.run(["lean", "-j2", "-o", out, mod + ".lean"],
                              cwd=WORK, env=env, stdout=subprocess.PIPE, text=True)
        print(proc.stdout, end="")
        proc.check_returncode()
    expected = ("'SymmetricPowerFunctoriality.literal_refutation' depends on axioms: "
                "[propext, Classical.choice, Quot.sound]")
    if expected not in proc.stdout:
        raise SystemExit("Unexpected axiom report, inspect the output above.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare-only", action="store_true", help="only download and extract")
    args = parser.parse_args()
    modules = prepare()
    print("Prepared", WORK)
    if not args.prepare_only:
        verify(modules)

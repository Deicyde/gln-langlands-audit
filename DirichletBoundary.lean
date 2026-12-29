/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The target section adapts the oddness decision, trivial zero sets and GRH statement from
https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjecturesForMathlib/NumberTheory/DirichletCharacter/Basic.lean#L24-L26
https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/Millennium/RiemannHypothesis.lean#L70-L97
The namespace is local to this audit. The theorem's statement becomes a proposition.
The proof below uses the reflection idea from gh-dv-openclaw's issue #34, as in
https://github.com/leanprover-community/riemann-hypothesis/blob/d27f71347abceb76cd37dc8a5fccbe556ec2be90/comparator/FormalConjecturesBridge.lean
and also handles imprimitive characters in the reverse direction.
-/
module
public import NewChallenge

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section

namespace DirichletBoundary

section Proof

open DirichletCharacter Complex

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}

/-- A primitive principal character has modulus one. -/
lemma right_half_plane (hp : χ.IsPrimitive) (hr : 1 ≤ s.re) : χ.LFunction s ≠ 0 := by
  by_cases h : χ = 1
  · have hq : q = 1 := (isPrimitive_def χ |>.mp hp).symm.trans (h ▸ conductor_one)
    subst q
    rw [LFunction_modOne_eq]
    exact riemannZeta_ne_zero_of_one_le_re hr
  exact LFunction_ne_zero_of_one_le_re χ (.inl h) hr

/-- A primitive nontrivial zero lies strictly to the right of the imaginary axis. -/
lemma left_half_plane (hp : χ.IsPrimitive) (hz : χ.LFunction s = 0)
    (hnt : s ∉ Int.cast '' trivialZeros χ) : 0 < s.re := by
  by_contra! hr
  have he : s ≠ 0 ∨ q ≠ 1 := by
    by_cases hq : q = 1
    · subst q
      left
      rintro rfl
      rw [LFunction_modOne_eq, riemannZeta_zero] at hz
      norm_num at hz
    exact .inr hq
  have hp' : χ⁻¹.IsPrimitive := (isPrimitive_def _).2
    ((conductor_inv χ).trans ((isPrimitive_def χ).1 hp))
  have hr' : 1 ≤ (1 - s).re := by simpa [sub_re] using hr
  have hs' : 1 - s ≠ 0 := by
    rintro h
    rw [h, zero_re] at hr'
    exact not_le_of_gt zero_lt_one hr'
  have hn := right_half_plane hp' hr'
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl hs'),
    hp'.completedLFunction_one_sub, inv_inv] at hn
  rw [LFunction_eq_completed_div_gammaFactor _ _ he, div_eq_zero_iff] at hz
  rcases hz with hc | hg
  · exact hn (by rw [hc, mul_zero, zero_div])
  apply hnt
  unfold trivialZeros
  by_cases hq : q = 1
  · rw [ite_eq_left hq]
    subst q
    have hev : χ.Even := map_one _
    rw [hev.gammaFactor_def, Gammaℝ_eq_zero_iff] at hg
    obtain ⟨_ | n, rfl⟩ := hg
    · simp at he
    · refine ⟨_, ⟨n, rfl⟩, ?_⟩
      push_cast
      ring
  rw [ite_eq_right hq]
  rcases χ.even_or_odd with hev | hod
  · rw [ite_eq_right hev.not_odd]
    rw [hev.gammaFactor_def, Gammaℝ_eq_zero_iff] at hg
    obtain ⟨n, rfl⟩ := hg
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    push_cast
    ring
  · rw [ite_eq_left hod]
    rw [hod.gammaFactor_def, Gammaℝ_eq_zero_iff] at hg
    obtain ⟨n, hn⟩ := hg
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    rw [← eq_sub_iff_add_eq] at hn
    rw [hn]
    push_cast
    ring

/-- Increasing the modulus introduces only factors nonzero on the open right half-plane. -/
lemma primitive_zero (hs : 0 < s.re) (hs₁ : s ≠ 1) (hz : χ.LFunction s = 0) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction s = 0 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (.inr hs₁)
  rw [changeLevel_primitiveCharacter, hz, eq_comm, mul_eq_zero] at h
  refine h.resolve_right (Finset.prod_ne_zero_iff.mpr ?_)
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hlt : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := calc
    _ = ‖χ.primitiveCharacter p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
    _ ≤ ‖(p : ℂ) ^ (-s)‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _ _)
    _ < 1 := by
      rw [norm_natCast_cpow_of_pos hprime.pos, neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_neg_of_pos hs)
  exact sub_ne_zero.mpr fun he => hlt.ne (by rw [← he, norm_one])

omit [NeZero q] in
lemma away_from_trivial (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    s ∉ Int.cast '' trivialZeros χ := by
  rintro ⟨a, ha, rfl⟩
  rw [intCast_re] at hs
  have hpos : 0 < a := by exact_mod_cast hs
  unfold trivialZeros at ha
  split_ifs at ha <;> obtain ⟨n, rfl⟩ := ha <;> omega

theorem strip_iff_full : StripGRH ↔ FullGRH := by
  constructor
  · intro h m _ ψ hp z hz hnt
    exact h ψ z (left_half_plane hp hz hnt)
      (lt_of_not_ge fun hr => right_half_plane hp hr hz) hz
  · intro h m _ ψ z hpos hlt hz
    let : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
    have hne : z ≠ 1 := fun he => hlt.ne (by rw [he, one_re])
    exact h _ _ ψ.primitiveCharacter_isPrimitive z (primitive_zero hpos hne hz)
      (away_from_trivial _ hpos)

end Proof

#print axioms strip_iff_full

end DirichletBoundary

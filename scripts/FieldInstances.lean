import Challenge

/-!
# Two number field instances at the interface with Challenge

These standalone checks prove the exact types of the two stubbed instance
declarations referenced directly by the audit. They do not replace or
modify any declarations in the vendored file.
-/
namespace GlnChallenge.Audit

theorem localField : type_of% LocalCorrespondence.instNumberFieldF :=
  fun x => x.nf

theorem pointField : type_of% WeilDeligneTheory.Pt.instNumberFieldSubtypeQbMemFldK :=
  fun x => { to_charZero := inferInstance, to_finiteDimensional := x.fd }

end GlnChallenge.Audit
#print axioms GlnChallenge.Audit.localField
#print axioms GlnChallenge.Audit.pointField

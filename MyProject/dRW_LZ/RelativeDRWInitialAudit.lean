import MyProject.dRW_LZ.RelativeDRWInitial

/-!
# Axiom audit for Theorem 5.6

This module is part of the library build.  Each `#guard_msgs` check fails
the build unless the declaration depends on exactly the axioms `propext`,
`Classical.choice` and `Quot.sound`; in particular a `sorry` anywhere in
the proof makes the build fail.
-/

#check @DRW.relativeDRW_isInitial
#check @DRW.relativeDRW_public
#check @DRW.RelativeDRWConclusion
#check @DRW.RelativeDRWTargetFactorData.hom
#check @DRW.RelativeDRWTargetFactorData.relativeDRWComplex_paper_object
/-- info: 'DRW.relativeDRW_isInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.relativeDRW_isInitial
/-- info: 'DRW.relativeDRW_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.relativeDRW_public
/-- info: 'DRW.RelativeDRWTargetFactorData.hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.RelativeDRWTargetFactorData.hom
/-- info: 'DRW.RelativeDRWTargetFactorData.relativeDRWInitial_isInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.RelativeDRWTargetFactorData.relativeDRWInitial_isInitial
/-- info: 'DRW.RelativeDRWTargetFactorData.relativeDRWInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.RelativeDRWTargetFactorData.relativeDRWInitial
/-- info: 'DRW.RelativeDRWTargetFactorData.relativeDRW_initiality_for_paper_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.RelativeDRWTargetFactorData.relativeDRW_initiality_for_paper_object
/-- info: 'DRW.RelativeDRWTargetFactorData.relativeDRWComplex_canonical_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.RelativeDRWTargetFactorData.relativeDRWComplex_canonical_target
/-- info: 'DRW.RelativeDRWTargetFactorData.relativeDRWComplex_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.RelativeDRWTargetFactorData.relativeDRWComplex_target
/-- info: 'DRW.RelativeDRWTargetFactorData.relativeDRWComplex_paper_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.RelativeDRWTargetFactorData.relativeDRWComplex_paper_object
/-- info: 'DRW.relativeDRWConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.relativeDRWConclusion
/-- info: 'DRW.FVProComplex.RelativeDRWPaperTarget.toFactorTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.FVProComplex.RelativeDRWPaperTarget.toFactorTarget
/-- info: 'DRW.RelativeDRWTargetFactorData.relativeDRWComplex_paper_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DRW.RelativeDRWTargetFactorData.relativeDRWComplex_paper_target

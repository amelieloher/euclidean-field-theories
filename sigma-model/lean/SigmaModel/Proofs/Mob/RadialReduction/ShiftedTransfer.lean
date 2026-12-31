module

public import SigmaModel.Proofs.Mob.RadialReduction.EnlargedTransfer
public import SigmaModel.Proofs.Mob.RadialReduction.Translation
public import SigmaModel.Proofs.Mob.RadialReduction.TestAlgebra

/-!
# Prediction of translated tensor tests
L5192 and L5222–L5227. A test selected at the canonical centre is read
at every translate using the same cutoff prediction and the scalar field.
-/

public section

namespace SigmaModel.MobRadialReduction

open scoped ENNReal NNReal Matrix
open MeasureTheory Bg

open Classical in
/-- Translate a local input test to its lifted window. -/
noncomputable def LocalTest.translate {n l R : ℕ} {A B : ℝ} {o : Lattice}
    (hB : 0 ≤ B) (F : LocalTest (spinWindow o R) n l A B) (z : Lattice) :
    LocalTest (spinWindow (o+z) R) n l A B :=
  F.restrict hB (windowShift o z R) (windowShift o z R).injective

/-- Reading a translate on the plane agrees with reading the original window
at the shifted lattice labels. -/
theorem LocalTest.translate_read {n l R : ℕ} {A B : ℝ} {o : Lattice}
    (hB : 0 ≤ B) (F : LocalTest (spinWindow o R) n l A B) (z : Lattice)
    (q : Lattice → Amb n) :
    (F.translate hB z).test (fun y => q y.1) = F.test (fun y => q (y.1+z)) := by
  unfold LocalTest.translate
  rw [LocalTest.restrict_test]
  simp only [windowShift_val]

open Classical in
/-- Translation of the full local cutoff formula on every output configuration. -/
theorem translated_formula {n l L r R R' : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) {g : StepGrid} (hg : g.IsLawful) (o z : Lattice)
    (Y : spinWindow (g.index o) R')
    {m m' : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (F : LocalTest (spinWindow o R) n l 1 m)
    (out : LocalTest (spinWindow (g.index o) R') n l 1 m') (b : ℝ)
    (hformula : ∀ q : Config (spinWindow (g.index o) R') n,
      out.test (ambientConfig q) =
        if spinGood b 3 q then
          spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) •
            D.predictOn g o Y F.test q else 0) :
    ∀ q : Config (spinWindow (g.index o+z) R') n,
      (out.translate hm' z).test (ambientConfig q) =
        if spinGood b 3 q then
          spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) •
            D.predictOn g (o+g.mat *ᵥ z) (windowShift _ z R' Y)
              (F.translate hm (g.mat *ᵥ z)).test q else 0 := by
  classical
  intro q
  let q₀ : Config Lattice n := fun y =>
    if h : y ∈ spinWindow (g.index o+z) R' then q ⟨y,h⟩
    else q (windowShift _ z R' Y)
  have he : (fun y : spinWindow (g.index o+z) R' => q₀ y.1) = q := by
    funext y
    simp [q₀,y.2]
  have hp := cutoff_prediction_up D hg o (g.index o) z R R' F.test
    (F.translate hm (g.mat *ᵥ z)).test
    (fun v => F.translate_read hm _ (fun y => v y)) Y b q₀
  have he' : (fun y : spinWindow (g.index o+z) R' => (q₀ y.1 : Amb n)) =
      ambientConfig q := congrArg ambientConfig he
  rw [he,he'] at hp
  rw [hp]
  let v : Config (spinWindow (g.index o) R') n := fun y => q₀ (y.1+z)
  change _ = (if spinGood b 3 v then
    spinChordCutoff (descendingCutoff 1 2) b (ambientConfig v) • D.predictOn g o Y F.test v
    else 0)
  rw [← hformula]
  rw [← he]
  exact out.translate_read hm' z (fun y => q₀ y)

open Classical in
/-- The canonical test and its prediction have the same scalar weak-divergence
bound on each translated input-output read, with support translated accordingly. -/
theorem shifted_transfer {n l L r i R R' : ℕ} [NeZero L]
    {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    (hg : (g i).IsLawful) (D : SpinAuxiliary L r n)
    (o z : Lattice) (Y : spinWindow ((g i).index o) R')
    {m m' : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (F : LocalTest (spinWindow o R) n l 1 m)
    (out : LocalTest (spinWindow ((g i).index o) R') n l 1 m')
    (hformula : ∀ q : Config (spinWindow ((g i).index o) R') n,
      out.test (ambientConfig q) =
        if spinGood (b (i+1)) 3 q then
          spinChordCutoff (descendingCutoff 1 2) (b (i+1)) (ambientConfig q) •
            D.predictOn (g i) o Y F.test q else 0)
    (hS : ∀ y : (spinAux L r).Grp 1,
      (g i).index o + ((spinAux L r).per 1).lift y ∈ spinWindow ((g i).index o) R')
    (p : ℝ≥0) (hp : 1 ≤ p) {Cd M T : ℝ} (hCd : 0 ≤ Cd) (hT : 0 ≤ T)
    (hb : 1 < b (i+1)) (hbi : 0 < b i)
    (hnoise : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ) (hsmall : spinNoise D.b * (2*D.σ^20) < 1)
    (hdiv : RadiusFieldTransferAt X g b β (i := i)
      (spinWindow (o+(g i).mat *ᵥ z) R)
      (spinWindow ((g i).index (o+(g i).mat *ᵥ z)) R') (o+(g i).mat *ᵥ z) D p Cd M)
    (htail : ((X.spinJoint (n := n) g b β i).map Prod.snd)
      {V | ¬spinGood (b (i+1)) 1
        (spinRestrict (X.per (i+1)) (spinWindow ((g i).index o+z) R') V)} ^ (p:ℝ)⁻¹ ≤
          ENNReal.ofReal T) (I : Fin l → Fin n) :
    ∃ (u : Config (X.Grp i) n × Config (X.Grp (i+1)) n → X.Grp i → Amb n)
      (err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ),
      StronglyMeasurable u ∧
      SpinLpLe (X.spinJoint g b β i) p err (Cd*(b i)^(-M)*(1+m)+2*T) ∧
      (∀ V, SpinWeakDivergence (X.locBelow g b β i V) (fun q => u (q,V))
        (fun q => F.test (fun y => q ((X.per i).proj (y.1+(g i).mat *ᵥ z))) I -
          out.test (fun y => V ((X.per (i+1)).proj (y.1+z))) I - err (q,V))) ∧
      ∀ q V x, (x ∉ (spinWindow (o+(g i).mat *ᵥ z) (6*r)).image (X.per i).proj →
        u (q,V) x = 0) ∧
        ‖u (q,V) x‖ ≤ Cd*spinNoise (b i)^2*((spinWindow o R).card:ℝ)*m := by
  classical
  let Δ := (g i).mat *ᵥ z
  have hindex : (g i).index (o+Δ) = (g i).index o+z := hg.index_add o z
  rw [hindex] at hdiv
  let F' := F.translate hm Δ
  let out' := out.translate hm' z
  let Y' := windowShift ((g i).index o) z R' Y
  have hS' (y : (spinAux L r).Grp 1) :
      (g i).index (o+Δ)+((spinAux L r).per 1).lift y ∈
        spinWindow ((g i).index o+z) R' := by
    rw [hindex,add_right_comm]
    simpa only [windowShift_val] using
      (windowShift ((g i).index o) z R' ⟨_,hS y⟩).2
  obtain ⟨u,err,hu,herr,hw,hfield⟩ := tensor_transfer_at_radius hp hCd hT hm hdiv Y' hS'
    F'.test out'.test F'.smooth out'.smooth hb hbi hnoise hσ hsmall F'.bound out'.bound
    F'.derivative (translated_formula D hg o z Y hm hm' F out _ hformula) htail I
  have hcard : (spinWindow (o+Δ) R).card = (spinWindow o R).card := by
    simpa using Fintype.card_congr (windowShift o Δ R).symm
  refine ⟨u,err,hu,herr,?_,?_⟩
  · intro V
    have heq (q : Config (X.Grp i) n) :
        F'.test (ambientConfig (spinRestrict (X.per i) (spinWindow (o+Δ) R) q)) =
          F.test (fun y => q ((X.per i).proj (y.1+Δ))) :=
      F.translate_read hm Δ (fun y => q ((X.per i).proj y))
    have hEq : out'.test (ambientConfig (spinRestrict (X.per (i+1))
        (spinWindow ((g i).index o+z) R') V)) =
          out.test (fun y => V ((X.per (i+1)).proj (y.1+z))) :=
      out.translate_read hm' z (fun y => V ((X.per (i+1)).proj y))
    simp only [Δ] at heq
    simpa only [heq,hEq] using hw V
  · intro q V x
    simp only [Δ] at hcard
    exact ⟨(hfield q V x).1,by simpa only [hcard] using (hfield q V x).2⟩

end SigmaModel.MobRadialReduction

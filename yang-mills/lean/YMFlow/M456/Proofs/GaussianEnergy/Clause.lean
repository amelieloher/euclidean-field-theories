module

public import YMFlow.M456.Proofs.GaussianEnergy.Field
import YMFlow.Lib.Gaussian.PH1
import YMFlow.Lib.Gaussian.PH2

/-!
# x.gaussianenergy, helper: (e.gaussianenergy) from the trace sums and the second moments

`E[(𝔣° - (𝒦𝔮)°)²] = E[(𝔣°)²] - T(𝔣,𝒦𝔮) + ½T(𝒦𝔮,𝒦𝔮)` by clause (b); `T(𝔣,𝒦𝔮) = 2E⟨𝔣A,𝔮A⟩` and
`½T(𝒦𝔮,𝒦𝔮) = ‖𝔮‖²_HS + E⟨𝔮A,K𝔮A⟩` (`Energy.lean`, `Field.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)}

theorem hs_part {S : Finset (Link ℤ × LieIdx N)} {q : LMat N} (hq : SuppIn S q) (hs : q.IsSymm) :
    ∑ w ∈ S, ∑ y ∈ S, q y w * q w y = q.hsNorm.toReal ^ 2 := by
  rw [hsNorm_supp hq]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by rw [hs y w, sq]

theorem K_part {C K : Kern} (hCs : ∀ x y : Link ℤ × LieIdx N, scalarCov C x y = scalarCov C y x) {S : Finset (Link ℤ × LieIdx N)} {q : LMat N}
    (hs : q.IsSymm) :
    ∑ x ∈ S, ∑ y ∈ S, ∑ x' ∈ S, ∑ w ∈ S, q x x' * scalarCov K x' y * q y w * scalarCov C w x =
      ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ S, ∑ b ∈ S, q x a * scalarCov K x y * q y b * scalarCov C a b := by
  calc ∑ x ∈ S, ∑ y ∈ S, ∑ x' ∈ S, ∑ w ∈ S, q x x' * scalarCov K x' y * q y w * scalarCov C w x
      = ∑ y ∈ S, ∑ x ∈ S, ∑ x' ∈ S, ∑ w ∈ S, q x x' * scalarCov K x' y * q y w * scalarCov C w x :=
        Finset.sum_comm
    _ = ∑ y ∈ S, ∑ x' ∈ S, ∑ x ∈ S, ∑ w ∈ S, q x x' * scalarCov K x' y * q y w * scalarCov C w x :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x' ∈ S, ∑ y ∈ S, ∑ x ∈ S, ∑ w ∈ S, q x x' * scalarCov K x' y * q y w * scalarCov C w x :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
        rw [hs x x', hCs w x]

/-- (e.gaussianenergy), given `E[(𝔣°)²] = σ²`. -/
theorem energy_identity (hM : Facts.Gauss.MomentStmt) {C K : Kern} (hA : IsCentredGaussianField P A (scalarCov C))
    [IsProbabilityMeasure P] (hkey : KeyId C K) {M : ℝ} (hM0 : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    (hCs : ∀ x y : Link ℤ × LieIdx N, scalarCov C x y = scalarCov C y x) (hKr : ∀ e, Summable fun f => |K e f|) (hKs : K.IsSymm)
    {S : Finset (Link ℤ × LieIdx N)} {f q : LMat N} (hf : SuppIn S f) (hfs : f.IsSymm) (hq : SuppIn S q)
    (hs : q.IsSymm) (hv : q.VanishesOnGrad) {σ : ℝ} (hσ : ∫ υ, centredQuad f C (A υ) ^ 2 ∂P = σ ^ 2) :
    ∫ υ, (centredQuad f C (A υ) - centredQuad (calK K q) C (A υ)) ^ 2 ∂P =
      σ ^ 2 - 2 * ∫ υ, vecInner (lmatApply f (A υ)) (lmatApply q (A υ)) ∂P + q.hsNorm.toReal ^ 2 +
        ∫ υ, ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
          lmatApply q (A υ) xy.1 * scalarCov K xy.1 xy.2 * lmatApply q (A υ) xy.2 ∂P := by
  have hd : ∀ a : Link ℤ × LieIdx N, scalarCov C a a ≤ M := fun a =>
    (le_abs_self _).trans (Lib.Gaussian.abs_scalarCov_le hM0 hCb a a)
  have hfa := hf.absSummable
  have hga : (calK K q).AbsSummable := summable_calK hKr hKs hq
  have hgs := Lib.Gaussian.calK_symm hKs hs
  have La := memLp_centredQuad hM hA hd f hfa
  have Lb := memLp_centredQuad hM hA hd (calK K q) hga
  have hab := integral_centredQuad_mul hM hA hd f (calK K q) hfa hga hgs
  have hbb := integral_centredQuad_mul hM hA hd (calK K q) (calK K q) hga hga hgs
  have ex : ∀ υ, (centredQuad f C (A υ) - centredQuad (calK K q) C (A υ)) ^ 2 =
      centredQuad f C (A υ) ^ 2 - 2 * (centredQuad f C (A υ) * centredQuad (calK K q) C (A υ)) +
        centredQuad (calK K q) C (A υ) * centredQuad (calK K q) C (A υ) := fun υ => by ring
  have iaa' : Integrable (fun υ => centredQuad f C (A υ) * centredQuad f C (A υ)) P := La.integrable_mul La
  have iaa : Integrable (fun υ => centredQuad f C (A υ) ^ 2) P := by simpa only [sq] using iaa'
  have iab : Integrable (fun υ => centredQuad f C (A υ) * centredQuad (calK K q) C (A υ)) P :=
    La.integrable_mul Lb
  have ibb : Integrable (fun υ => centredQuad (calK K q) C (A υ) * centredQuad (calK K q) C (A υ)) P :=
    Lb.integrable_mul Lb
  have i2 : Integrable (fun υ => 2 * (centredQuad f C (A υ) * centredQuad (calK K q) C (A υ))) P :=
    iab.const_mul 2
  have i1 : Integrable (fun υ => centredQuad f C (A υ) ^ 2 -
      2 * (centredQuad f C (A υ) * centredQuad (calK K q) C (A υ))) P := iaa.sub i2
  rw [integral_congr_ae (Filter.Eventually.of_forall ex), integral_add i1 ibb, integral_sub iaa i2,
    integral_const_mul, hσ, hab, hbb]
  have tf := trT_calK hkey hM0 hCb hCs hKr hKs hq hs hv hfa
  have tg := trT_calK_self hkey hM0 hCb hCs hKr hKs hq hs hv
  unfold trT at tf tg
  rw [tf, tg, tsum_supp_hcon hCs hf hfs, integral_vecInner hA hf hq, integral_quadK hA hq K, hs_part hq hs,
    K_part hCs hs]
  ring

end YMFlow.M456.Proofs.GaussianEnergy

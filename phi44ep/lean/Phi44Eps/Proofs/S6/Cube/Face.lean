module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Statements.S6.Cube
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S6.Cube.Fold
import Phi44Eps.Proofs.S6.Cube.RandomSets
import Phi44Eps.Proofs.S6.Cube.Tails
import Phi44Eps.Proofs.S6.Cube.Volume
import Phi44Eps.Proofs.S6.KernelReflection.Proof
import Phi44Eps.Proofs.S6.Monotone.Reflection

/-!
# The random set of one face (paper, Lemma 6.9, lines 1586–1607)

For one face `i` of the cube there is a random set `ℋ ⊂ 𝒬_n` with `E[G̃_ℋ(0,x)] ≤ G_R(x) - G_R(ϑ_i x)` and `ℙ(y ∉ ℋ) ≤ C_θ δ_i(y)^{-3/2}` for all `x, y ∈ 𝒬_n` (e.bubble.good).
It comes from the folding of the free law in a large finite set `Λ` with `ϑ_iΛ = Λ`; the limit `Λ ↑ ℤ³` is taken in the bounds, by `exists_expect_le`.

* `isFerromagnetic_cubeMatrix`: the matrix (e.bubble.JS) is a ferromagnet on every subset of the cube.
* `foldLoss_le`: the bound of the number (e.bubble.fold2), line 1602.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CubeSet

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {n : ℕ}

/-! ### The kernel in the cube -/

/-- Points with positive distance to the plane are on the same side. -/
private theorem sameSide_of_faceDist (i : CubeFace) {x y : Site} (hx : 0 < faceDist n i x) (hy : 0 < faceDist n i y) : (facePlane n i).SameSide x y := by
  have h : (i.2 : ℤ) * i.2 = 1 := Int.units_coe_mul_self i.2
  have e : (facePlane n i).height x * (facePlane n i).height y = 4 * (faceDist n i x * faceDist n i y) := by
    calc _ = (i.2 : ℤ) * i.2 * ((facePlane n i).height x * (facePlane n i).height y) := by rw [h, one_mul]
      _ = (i.2 * (facePlane n i).height x) * (i.2 * (facePlane n i).height y) := by ring
      _ = _ := by rw [height_facePlane, height_facePlane]; ring
  rw [LatticePlane.SameSide, e]
  positivity

/-- `J_R(x, ϑ_i y) ≤ J_R(x,y)` in the half space of the face (e.bubble.Jreflect). -/
theorem kernel_reflect_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hR : 0 < R) (i : CubeFace) {x y : Site} (hxy : x ≠ y) (hx : 0 < faceDist n i x)
    (hy : 0 < faceDist n i y) :
    interactionKernel ε lam (cutKernel ε R) (x - (facePlane n i).reflect y) ≤ interactionKernel ε lam (cutKernel ε R) (x - y) :=
  kernelReflection ε hε.1 hε.2 lam _ (Or.inr ⟨R, hR, rfl⟩) _ x y hxy (sameSide_of_faceDist i hx hy)

/-- The matrix (e.bubble.JS) is a ferromagnet on the subsets of the cube. -/
theorem isFerromagnetic_cubeMatrix (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hR : 0 < R) {S : Finset Site} (hS : S ⊆ cube n) :
    IsFerromagnetic fun u v : S => cubeMatrix n (interactionKernel ε lam (cutKernel ε R)) u v := by
  have hD : IsCutoff ε (cutKernel ε R) := Or.inr ⟨R, hR, rfl⟩
  have hJ := TwoPointFold.isInteractionKernel_of_isCutoff hε lam hD
  have hsymm (x y : Site) : interactionKernel ε lam (cutKernel ε R) (x - y) = interactionKernel ε lam (cutKernel ε R) (y - x) := by
    rw [← hJ.1, neg_sub]
  refine ⟨Matrix.IsSymm.ext fun u v => ?_, fun u v huv => sub_nonneg.2 (sup'_le _ _ fun i _ => ?_)⟩
  · have h (i : CubeFace) : interactionKernel ε lam (cutKernel ε R) (v - (facePlane n i).reflect u) =
        interactionKernel ε lam (cutKernel ε R) (u - (facePlane n i).reflect v) := by
      rw [← TwoPointFold.interactionKernel_reflect hε lam hD (facePlane n i), LatticePlane.reflect_reflect, hsymm]
    simp only [cubeMatrix, h, hsymm v.1 u.1]
  · exact kernel_reflect_le hε lam hR i (fun e => huv (Subtype.ext e)) (one_le_faceDist (hS u.2) i) (one_le_faceDist (hS v.2) i)

/-- `G̃_𝒮(0,x)` increases with `𝒮`. -/
theorem cubeTwoPoint_mono (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {S T : Finset Site} (hST : S ⊆ T) (hT : T ⊆ cube n) (x y : Site) :
    cubeTwoPoint ε g lam R n S x y ≤ cubeTwoPoint ε g lam R n T x y :=
  ferroTwoPointOn_le hgb (isFerromagnetic_cubeMatrix hε lam hR (hST.trans hT)) (isFerromagnetic_cubeMatrix hε lam hR hT) (f := id) (fun _ h => hST h)
    Function.injective_id.injOn (fun _ _ _ _ => le_rfl) x y

theorem cubeTwoPoint_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {S : Finset Site} (hS : S ⊆ cube n) (x y : Site) :
    0 ≤ cubeTwoPoint ε g lam R n S x y :=
  ferroTwoPointOn_nonneg hgb (isFerromagnetic_cubeMatrix hε lam hR hS) x y

/-! ### The folding of a finite set -/

section Finite

variable {Λ : Finset Site} {i : CubeFace}

/-- The reflection on `Λ = ϑΛ`. -/
private def foldMap (hΛ : ∀ z ∈ Λ, (facePlane n i).reflect z ∈ Λ) (z : Λ) : Λ := ⟨(facePlane n i).reflect z, hΛ z z.2⟩

/-- The half of `Λ`. -/
private def half (n : ℕ) (i : CubeFace) (Λ : Finset Site) : Finset Λ := univ.filter fun z => 0 < faceDist n i z

private theorem mem_half {z : Λ} : z ∈ half n i Λ ↔ 0 < faceDist n i z := by simp [half]

private theorem reflect_eq_self {x : Site} (h : faceDist n i x = 0) : (facePlane n i).reflect x = x := by
  have hs : (i.2 : ℤ) * i.2 = 1 := Int.units_coe_mul_self i.2
  funext k
  by_cases hk : k = i.1
  · subst hk
    simp only [faceDist] at h
    simp only [facePlane, LatticePlane.reflect, ite_true]
    linear_combination (2 * (i.2 : ℤ)) * h + 2 * x i.1 * hs
  · simp only [facePlane, LatticePlane.reflect, ite_eq_right hk]

private theorem isFolding_half (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hR : 0 < R) (hΛ : ∀ z ∈ Λ, (facePlane n i).reflect z ∈ Λ) :
    IsFolding (kernelMatrix (interactionKernel ε lam (cutKernel ε R)) Λ) (foldMap hΛ) (half n i Λ) := by
  have hd (z : Λ) : faceDist n i (foldMap hΛ z) = -faceDist n i z := faceDist_reflect n i z
  refine ⟨fun z => Subtype.ext ((facePlane n i).reflect_reflect z), fun u v => ?_,
    fun u hu hu' => ?_, fun u hu hu' => ?_, fun u hu v hv huv => ?_⟩
  · change interactionKernel ε lam (cutKernel ε R) ((facePlane n i).reflect u.1 - (facePlane n i).reflect v.1) = interactionKernel ε lam (cutKernel ε R) (u.1 - v.1)
    exact TwoPointFold.interactionKernel_reflect hε lam (Or.inr ⟨R, hR, rfl⟩) (facePlane n i) u.1 v.1
  · have h1 := mem_half.1 hu
    have h2 := mem_half.1 hu'
    rw [hd] at h2
    omega
  · have h1 : ¬0 < faceDist n i u := fun h => hu (mem_half.2 h)
    have h2 : ¬0 < faceDist n i (foldMap hΛ u) := fun h => hu' (mem_half.2 h)
    rw [hd] at h2
    exact Subtype.ext (reflect_eq_self (by omega))
  · exact sub_nonneg.2 (kernel_reflect_le hε lam hR i (fun e => huv (Subtype.ext e)) (mem_half.1 hu) (mem_half.1 hv))

/-- The number (e.bubble.fold2) for one site (line 1602). `C₁` bounds the two-point function and its decay, `C₂` the tail of `J_R`. -/
private theorem foldLoss_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (hΛ : ∀ z ∈ Λ, (facePlane n i).reflect z ∈ Λ) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hJ : HasTail (interactionKernel ε lam (cutKernel ε R)) C₂) {μ : Measure (Λ → ℝ)} (h1 : ∀ u v : Λ, pairMoment μ u v ≤ C₁)
    (h2 : ∀ (d : ℤ) (u v : Λ), 1 ≤ d → (∃ k, d ≤ |(u.1 - v.1) k|) → pairMoment μ u v ≤ C₁ * (d : ℝ) ^ (-(3 / 2) : ℝ))
    {y : Λ} (hy : 1 ≤ faceDist n i y) :
    foldLoss μ (kernelMatrix (interactionKernel ε lam (cutKernel ε R)) Λ) (foldMap hΛ) (half n i Λ) y ≤ 6 * C₁ * C₂ * (faceDist n i y : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hJ0 := (TwoPointFold.isInteractionKernel_of_isCutoff hε lam (Or.inr ⟨R, hR, rfl⟩ : IsCutoff ε (cutKernel ε R))).2.1
  have hq : 0 ≤ (faceDist n i y : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by exact_mod_cast zero_le_one.trans hy) _
  have hinj : Function.Injective fun v : Λ => y.1 - v.1 := fun v v' e => Subtype.ext (sub_right_injective e)
  have hne {v : Λ} (hv : v ≠ y) : y.1 - v.1 ≠ 0 := fun e => hv (Subtype.ext (sub_eq_zero.1 e).symm)
  have hfar {v : Λ} (hv : v ∈ (half n i Λ)ᶜ) : ∃ k, faceDist n i y ≤ |(y.1 - v.1) k| := by
    have h3 : ¬0 < faceDist n i v := fun h => mem_compl.1 hv (mem_half.2 h)
    have h4 := faceDist_sub_le n i y v
    exact ⟨i.1, by omega⟩
  have hyP : y ∈ half n i Λ := mem_half.2 (by omega)
  have e1 : ∑ v ∈ (half n i Λ)ᶜ, interactionKernel ε lam (cutKernel ε R) (y.1 - v.1) * (pairMoment μ y v + pairMoment μ (foldMap hΛ y) v) ≤
      C₂ * (faceDist n i y : ℝ) ^ (-(3 / 2) : ℝ) * (C₁ + C₁) := by
    refine le_trans (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (add_le_add (h1 _ _) (h1 _ _)) (hJ0 _ (hne fun e => mem_compl.1 hv (e ▸ hyP)))) ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hJ.sum_le hinj.injOn hy fun v hv => hfar hv) (by positivity)
  have e2 : ∑ v ∈ half n i Λ \ {y}, interactionKernel ε lam (cutKernel ε R) (y.1 - v.1) * pairMoment μ y (foldMap hΛ v) ≤
      C₂ * (C₁ * (faceDist n i y : ℝ) ^ (-(3 / 2) : ℝ)) := by
    have hv' {v : Λ} (hv : v ∈ half n i Λ \ {y}) : v ≠ y := fun e => (mem_sdiff.1 hv).2 (mem_singleton.2 e)
    refine le_trans (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (h2 (faceDist n i y) _ _ hy ⟨i.1, ?_⟩) (hJ0 _ (hne (hv' hv)))) ?_
    · have h3 := mem_half.1 (mem_sdiff.1 hv).1
      have h4 := faceDist_sub_le n i y (foldMap hΛ v)
      have h5 : faceDist n i (foldMap hΛ v) = -faceDist n i v := faceDist_reflect n i v
      omega
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hJ.sum_le_of_ne hinj.injOn fun v hv => hne (hv' hv)) (by positivity)
  have e3 : foldLoss μ (kernelMatrix (interactionKernel ε lam (cutKernel ε R)) Λ) (foldMap hΛ) (half n i Λ) y =
      2 * (∑ v ∈ (half n i Λ)ᶜ, interactionKernel ε lam (cutKernel ε R) (y.1 - v.1) * (pairMoment μ y v + pairMoment μ (foldMap hΛ y) v) +
        ∑ v ∈ half n i Λ \ {y}, interactionKernel ε lam (cutKernel ε R) (y.1 - v.1) * pairMoment μ y (foldMap hΛ v)) := by
    unfold foldLoss kernelMatrix
    congr!
  rw [e3]
  linarith

end Finite

/-! ### The limit `Λ ↑ ℤ³` -/

private theorem tendsto_symmetrize (P : LatticePlane) : Tendsto (fun Λ : Finset Site => Λ ∪ Λ.image P.reflect) atTop atTop :=
  tendsto_atTop_mono (fun _ => subset_union_left) tendsto_id

private theorem symmetrize_reflect (P : LatticePlane) (Λ : Finset Site) : ∀ z ∈ Λ ∪ Λ.image P.reflect, P.reflect z ∈ Λ ∪ Λ.image P.reflect := by
  intro z hz
  rcases mem_union.1 hz with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 h
    rw [P.reflect_reflect]
    exact mem_union_left _ hw

/-- **The random set of one face.** -/
theorem exists_face_set (θ : ℝ) (hθ : 0 < θ) : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R : ℝ, 0 < R →
    cutSusceptibility ε g lam R < ⊤ → bubbleSum ε g lam R ≤ 1 / θ → ∀ n : ℕ, 1 ≤ n → ∀ i : CubeFace, ∃ ℋ : RandomSubset (cube n),
      (∀ x ∈ cube n, ℋ.expect (fun S => cubeTwoPoint ε g lam R n S 0 x) ≤
        twoPoint (cutLaw ε g lam R 0) x - twoPoint (cutLaw ε g lam R 0) ((facePlane n i).reflect x)) ∧
      ∀ y ∈ cube n, ℋ.prob (fun S => y ∉ S) ≤ C * (faceDist n i y : ℝ) ^ (-(3 / 2) : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hG⟩ := exists_twoPoint_tail θ hθ
  obtain ⟨C₂, hC₂, hT⟩ := exists_hasTail
  refine ⟨6 * C₁ * C₂, by positivity, fun ε hε g lam hgb R hR hχ hB n hn i => ?_⟩
  obtain ⟨hG1, hG2⟩ := hG ε hε g lam hgb R hR hχ hB
  have hD : IsCutoff ε (cutKernel ε R) := Or.inr ⟨R, hR, rfl⟩
  have hJ := TwoPointFold.isInteractionKernel_of_isCutoff hε lam hD
  have h0 : (0 : Site) ∈ cube n := mem_cube.2 fun k => by simp; omega
  set M := pairMoment (cutLaw ε g lam R 0) with hM
  let F : cube n ⊕ cube n → Finset Site → ℝ := Sum.elim (fun x S => cubeTwoPoint ε g lam R n S 0 x) fun y S => if ↑y ∈ S then 0 else 1
  let c : cube n ⊕ cube n → ℝ := Sum.elim (fun x => M 0 x - M 0 ((facePlane n i).reflect x)) fun y => 6 * C₁ * C₂ * (faceDist n i y : ℝ) ^ (-(3 / 2) : ℝ)
  obtain ⟨ℋ, hℋ⟩ := exists_expect_le (S := cube n) F c fun δ hδ => by
    -- a large symmetric set
    have hlim (x : cube n) := (((FreeInequalities.tendsto_pairMoment hgb hJ 0 x).sub (FreeInequalities.tendsto_pairMoment hgb hJ 0 ((facePlane n i).reflect x))).comp
      (tendsto_symmetrize (facePlane n i))).eventually_lt_const (lt_add_of_pos_right (M 0 x - M 0 ((facePlane n i).reflect x)) hδ)
    obtain ⟨Λ₁, hΛ₁, hcube⟩ := ((eventually_all.2 hlim).and (eventually_ge_atTop (cube n))).exists
    set Λ := Λ₁ ∪ Λ₁.image (facePlane n i).reflect with hΛdef
    have hΛ : ∀ z ∈ Λ, (facePlane n i).reflect z ∈ Λ := symmetrize_reflect _ _
    have hsub : cube n ⊆ Λ := fun z hz => mem_union_left _ (hcube hz)
    obtain ⟨r, hr⟩ := FreeInequalities.exists_retract (hsub h0)
    have hrd {x : Site} (hx : x ∈ cube n) : faceDist n i (r x) = faceDist n i x := by rw [hr x (hsub hx)]
    have hrP {x : Site} (hx : x ∈ cube n) : r x ∈ half n i Λ := mem_half.2 (by have := one_le_faceDist hx i; rw [hrd hx]; omega)
    -- the two-point functions in `Λ`
    set μ := ferroLaw g (-lam) (kernelMatrix (interactionKernel ε lam (cutKernel ε R)) Λ) 0 with hμ
    have hrr (z : Λ) : r z = z := Subtype.ext (hr z z.2)
    have hbox (u v : Λ) : pairMoment μ u v = pairMoment (boxLaw g (-lam) (interactionKernel ε lam (cutKernel ε R)) Λ 0) u v := by
      rw [FreeInequalities.pairMoment_boxLaw g (-lam) _ hr u.2 v.2, hrr, hrr]
    have hle (u v : Λ) : pairMoment μ u v ≤ twoPoint (cutLaw ε g lam R 0) (u.1 - v.1) := by
      rw [hbox, TwoPointFold.twoPoint_sub hε hgb hD]
      exact FreeInequalities.pairMoment_boxLaw_le hgb hJ Λ u v
    obtain ⟨𝒢, h1, h2⟩ := exists_fold hgb (isFerromagnetic_kernelMatrix hJ Λ) (isFolding_half hε lam hR hΛ)
    let f (W : Finset Λ) : Finset Site := (cube n).filter fun x => r x ∈ W
    have hf (W : Finset Λ) : f W ⊆ cube n := filter_subset _ _
    refine ⟨mapSet 𝒢 f fun W _ => hf W, Sum.rec (fun x => ?_) fun y => ?_⟩
    · rw [expect_mapSet]
      have h3 := h1 _ (hrP h0) _ (hrP x.2)
      refine (RandomSubset.expect_mono 𝒢 fun W hW => ?_).trans (h3.trans ?_)
      · refine ferroTwoPointOn_le hgb (isFerromagnetic_cubeMatrix hε lam hR (hf W)) (isFerromagnetic_folded (isFerromagnetic_kernelMatrix hJ Λ) (isFolding_half hε lam hR hΛ) hW)
          (f := r) (fun y hy => (mem_filter.1 hy).2) (fun y hy z hz e => ?_) (fun u hu v hv => ?_) 0 x
        · rw [← hr y (hsub (hf W hy)), ← hr z (hsub (hf W hz)), e]
        · have e1 : foldedMatrix (kernelMatrix (interactionKernel ε lam (cutKernel ε R)) Λ) (foldMap hΛ) (r u) (r v) =
              interactionKernel ε lam (cutKernel ε R) (u - v) - interactionKernel ε lam (cutKernel ε R) (u - (facePlane n i).reflect v) := by
            simp only [foldedMatrix, kernelMatrix, foldMap, hr u (hsub (hf W hu)), hr v (hsub (hf W hv))]
          rw [e1]
          exact sub_le_sub_left (le_sup' (fun i : CubeFace => interactionKernel ε lam (cutKernel ε R) (u - (facePlane n i).reflect v)) (mem_univ i)) _
      · have h4 := (hΛ₁ x).le
        have e2 : (foldMap hΛ (r x) : Site) = (facePlane n i).reflect x := by simp only [foldMap, hr x (hsub x.2)]
        rw [← hμ, hbox, hbox, e2, hr 0 (hsub h0), hr x (hsub x.2)]
        exact h4
    · rw [expect_mapSet]
      have h3 := h2 _ (hrP y.2)
      rw [prob_not_mem] at h3
      have h4 := foldLoss_le (lam := lam) hε hR hΛ hC₁ (hT ε hε lam R hR) (μ := μ) (fun u v => (hle u v).trans (hG1 _))
        (fun d u v hd hk => (hle u v).trans (hG2 d _ hd hk)) (y := r y) (by rw [hrd y.2]; exact one_le_faceDist y.2 i)
      rw [hrd y.2] at h4
      refine le_trans (le_of_eq (congrArg _ (funext fun W => ?_))) ((h3.trans h4).trans (le_add_of_nonneg_right hδ.le))
      have e : (y : Site) ∈ f W ↔ r y ∈ W := ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨y.2, h⟩⟩
      by_cases h : r y ∈ W
      · exact (ite_eq_left (e.2 h)).trans (ite_eq_left h).symm
      · exact (ite_eq_right fun h' => h (e.1 h')).trans (ite_eq_right h).symm
  refine ⟨ℋ, fun x hx => hℋ (.inl ⟨x, hx⟩), fun y hy => ?_⟩
  rw [prob_not_mem]
  exact hℋ (.inr ⟨y, hy⟩)

end Phi44Eps.Proofs.CubeSet

module

public import SigmaModel.Proofs.Stiff.RegularSize.LinearFieldJets
public import SigmaModel.Proofs.Stiff.RegularSize.RotationField
public import SigmaModel.Proofs.Stiff.JetStep.Symmetric
public import SigmaModel.Proofs.Compact.Quartic.Normalized

/-! # Rotation subtraction in the bare mean for RegularSizeEstimate (P2:L2654–2658). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact

theorem rotated_slot_jet {R n m : ℕ} [NeZero R] {τ : ℝ}
    {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart τ)))
    (hrot : ∀ r q, q ∈ chart τ → U (rotConfig r q) = U q)
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    {A : Amb n →L[ℝ] Amb n} (hA : Bg.SpinSkew A)
    (u : Fin (m+1) → Site R R → Amb n) :
    let f := normalizedExtension U
    let y : Site R R → Amb n := fun x => q x
    iteratedFDeriv ℝ (m+2) f y (Fin.snoc u (A ∘ y)) =
      -∑ i : Fin (m+1), iteratedFDeriv ℝ (m+1) f y
        (Fin.snoc (u ∘ i.succAbove) (A ∘ u i)) := by
  intro f y
  let T : (Site R R → Amb n) →L[ℝ] (Site R R → Amb n) :=
    ContinuousLinearMap.pi (fun x => A.comp (ContinuousLinearMap.proj x))
  have hTy (v : Site R R → Amb n) : T v = A ∘ v := rfl
  have hy : y ∈ ambientChart (chart τ) := by
    have hn (x : Site R R) : y x ≠ 0 := norm_ne_zero_iff.mp (by simp [y])
    have he : (fun x => unitSpin (y x) (hn x)) = q := by
      funext x
      exact Subtype.ext (CompactMinimumComparison.hat_coe (q x))
    exact ⟨hn, he ▸ hq⟩
  have hopen := CompactMinimumComparison.ambientChart_open (R := R) (n := n) τ
  have hs : ContDiffAt ℝ ((m+2 : ℕ) : WithTop ENat) f y :=
    ((hU y hy).contDiffAt (hopen.mem_nhds hy)).of_le (by simp)
  have hzero : (fun z => fderiv ℝ f z (T z)) =ᶠ[nhds y] (fun _ => 0) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    rw [hTy]
    exact normalized_rotation_derivative hU hrot hA hz
  simpa only [hTy] using linear_field_invariance_jet hs T hzero u

private theorem permute_update_last {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {m : ℕ} (hf : ContDiffAt ℝ ((m+1 : ℕ) : WithTop ENat) f x)
    (u : Fin (m+1) → E) (i : Fin (m+1)) (w : E) :
    iteratedFDeriv ℝ (m+1) f x (Function.update u i w) =
      iteratedFDeriv ℝ (m+1) f x (Fin.snoc (u ∘ i.succAbove) w) := by
  let σ := (finSuccEquiv' (Fin.last m)).trans (finSuccEquiv' i).symm
  let b := Function.update u i w
  have he : b ∘ σ = Fin.snoc (u ∘ i.succAbove) w := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have hσ : σ (Fin.last m) = i :=
        (congrArg (finSuccEquiv' i).symm (finSuccEquiv'_at (Fin.last m))).trans
          (finSuccEquiv'_symm_none i)
      rw [Function.comp_apply, hσ, Fin.snoc_last]
      exact Function.update_self i w u
    · have hk : σ k.castSucc = i.succAbove k := by
        simp only [σ, Equiv.trans_apply, ← Fin.succAbove_last (n := m),
          finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
      simp only [Function.comp_apply, hk, b, Function.update_of_ne (Fin.succAbove_ne i k),
        Fin.snoc_castSucc]
  rw [← he, ReferenceJetStep.iteratedFDeriv_perm hf]

/-- Subtracting the simultaneous rotation in one slot trades the original
derivative for a sum of derivatives of one lower order. -/
theorem subtract_rotated_slot {R n m : ℕ} [NeZero R] {τ : ℝ}
    {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart τ)))
    (hrot : ∀ r q, q ∈ chart τ → U (rotConfig r q) = U q)
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    {A : Amb n →L[ℝ] Amb n} (hA : Bg.SpinSkew A)
    (u : Fin (m+2) → Site R R → Amb n) (i : Fin (m+2)) :
    let f := normalizedExtension U
    let y : Site R R → Amb n := fun x => q x
    let v := u ∘ i.succAbove
    iteratedFDeriv ℝ (m+2) f y u =
      iteratedFDeriv ℝ (m+2) f y (Function.update u i (u i - A ∘ y)) -
        ∑ j : Fin (m+1), iteratedFDeriv ℝ (m+1) f y
          (Fin.snoc (v ∘ j.succAbove) (A ∘ v j)) := by
  intro f y v
  let H := iteratedFDeriv ℝ (m+2) f y
  have hs : ContDiffAt ℝ ((m+2 : ℕ) : WithTop ENat) f y :=
    (CompactQuartic.smooth_at_config hU hq).of_le (by simp)
  rw [H.map_update_sub, Function.update_eq_self]
  have h := rotated_slot_jet hU hrot hq hA v
  change H (Fin.snoc v (A ∘ y)) = _ at h
  have he : H (Function.update u i (A ∘ y)) = H (Fin.snoc v (A ∘ y)) :=
    permute_update_last hs u i _
  rw [he, h]
  abel


/-- Subtract one simultaneous rotation per slot. Bounds for the lower derivatives
are used on the partially corrected tuple at each stage. -/
theorem subtract_rotation_fields {R n m : ℕ} [NeZero R] {τ : ℝ}
    {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart τ)))
    (hrot : ∀ r q, q ∈ chart τ → U (rotConfig r q) = U q)
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (u : Fin (m+2) → Site R R → Amb n) (A : Fin (m+2) → Amb n →L[ℝ] Amb n)
    (hA : ∀ i, Bg.SpinSkew (A i)) :
    let f := normalizedExtension U
    let y : Site R R → Amb n := fun x => q x
    let w k (i : Fin (m+2)) := if i.val < k then u i - A i ∘ y else u i
    let v (i : Fin (m+2)) := w i.val ∘ i.succAbove
    iteratedFDeriv ℝ (m+2) f y u =
      iteratedFDeriv ℝ (m+2) f y (fun i => u i - A i ∘ y) -
        ∑ i : Fin (m+2), ∑ j : Fin (m+1), iteratedFDeriv ℝ (m+1) f y
          (Fin.snoc (v i ∘ j.succAbove) (A i ∘ v i j)) := by
  classical
  intro f y w v
  let H := iteratedFDeriv ℝ (m+2) f y
  let B (i : Fin (m+2)) := ∑ j : Fin (m+1), iteratedFDeriv ℝ (m+1) f y
    (Fin.snoc (v i ∘ j.succAbove) (A i ∘ v i j))
  have h0 : w 0 = u := by funext i; simp [w]
  have hn : w (m+2) = fun i => u i - A i ∘ y := by funext i; simp [w, i.isLt]
  have he (i : Fin (m+2)) :
      Function.update (w i.val) i (w i.val i - A i ∘ y) = w (i.val+1) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [w]
    · rw [Function.update_of_ne hji]
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hh : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp only [w, hh]
  have hs (i : Fin (m+2)) : H (w (i.val+1)) - H (w i.val) = B i := by
    have hi := subtract_rotated_slot hU hrot hq (hA i) (w i.val) i
    change H (w i.val) = H (Function.update (w i.val) i (w i.val i - A i ∘ y)) - B i at hi
    rw [he] at hi
    linarith
  have hsum : ∑ i : Fin (m+2), (H (w (i.val+1)) - H (w i.val)) =
      H (w (m+2)) - H (w 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => H (w (k+1)) - H (w k))]
    exact Finset.sum_range_sub (fun k => H (w k)) (m+2)
  have h := hsum
  simp only [hs, h0, hn] at h
  change H u = H (fun i => u i - A i ∘ y) - ∑ i, B i
  linarith


/-- Expand a multilinear jet in its site arguments. Each occurrence is indexed
separately, including tuples which repeat a site. -/
theorem iteratedFDeriv_site_sum {X : Type*} [Fintype X] [DecidableEq X] {n m : ℕ}
    (U : Config X n → ℝ) (q : Config X n) (u : Fin m → X → Amb n) :
    iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (q x : Amb n)) u =
      ∑ I : Fin m → X, jet U q I (fun i => u i (I i)) := by
  classical
  let H := iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (q x : Amb n))
  have hsum (i : Fin m) : (∑ x : X, Pi.single x (u i x)) = u i := by
    funext x
    simp [Finset.sum_apply]
  change H u = _
  calc
    _ = H (fun i => ∑ x : X, Pi.single x (u i x)) := by simp only [hsum]
    _ = ∑ I : Fin m → X, H (fun i => Pi.single (I i) (u i (I i))) :=
      H.map_sum (fun i x => Pi.single x (u i x))
    _ = _ := rfl

/-- A labelled jet estimate on the unit balls extends with one product of
direction norms. -/
theorem abs_jet_le_mul_prod {X : Type*} [Fintype X] [DecidableEq X] {n m : ℕ}
    {U : Config X n → ℝ} {q : Config X n} {I : Fin m → X} {B : ℝ}
    (h : ∀ u : Fin m → Amb n, (∀ i, ‖u i‖ ≤ 1) → |jet U q I u| ≤ B)
    (u : Fin m → Amb n) :
    |jet U q I u| ≤ B * ∏ i, ‖u i‖ := by
  classical
  by_cases hz : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := hz
    have hz' : jet U q I u = 0 := by
      unfold jet
      apply ContinuousMultilinearMap.map_coord_zero _ i
      simp [hi]
    have hp : (∏ i, ‖u i‖) = 0 :=
      Finset.prod_eq_zero (f := fun j => ‖u j‖) (Finset.mem_univ i)
        (by rw [hi, norm_zero])
    simp [hz', hp]
  · push Not at hz
    let v (i : Fin m) := ‖u i‖⁻¹ • u i
    have hv (i : Fin m) : ‖v i‖ ≤ 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz i))]
    let H := iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (q x : Amb n))
    have he (i : Fin m) : (Pi.single (I i) (u i) : X → Amb n) =
        ‖u i‖ • Pi.single (I i) (v i) := by
      rw [← Pi.single_smul]
      dsimp only [v]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hz i)), one_smul]
    unfold jet
    change |H (fun i => Pi.single (I i) (u i))| ≤ _
    simp only [he, H.map_smul_univ, smul_eq_mul, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg (u i))]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (h v hv) (Finset.prod_nonneg fun i _ => norm_nonneg _)


end SigmaModel.RegularSizeEstimate

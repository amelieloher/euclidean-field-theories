module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Estimate
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Defs.Stiff.Input

/-! # The first jets of the pinned exponent

For `CalCancelFirstDerivative` (P2:L4904–4912): the derivative of the smooth part of the pinned
weight along the coarse line and along a free spin, from the first jets of the incoming energy,
of the history factor and of the centres. -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Compact Stiff Cal
open scoped RealInnerProductSpace Topology

variable {g : Grid} {d : ℕ}

/-- The derivative of the normalized spin of a curve through a unit vector, with a tangent
velocity, is that velocity. -/
theorem hasDerivAt_hat_curve {n : ℕ} {f : ℝ → Amb n} {f' : Amb n} (hf : HasDerivAt f f' 0)
    (h0 : ‖f 0‖ = 1) (ho : ⟪f 0, f'⟫ = 0) : HasDerivAt (fun τ => hat (f τ)) f' 0 := by
  have h1 := hf.norm_sq
  rw [ho, mul_zero] at h1
  have h2 : HasDerivAt (fun τ => ‖f τ‖) 0 0 := by
    have h := h1.sqrt (by simp [h0])
    rw [zero_div] at h
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => (Real.sqrt_sq (norm_nonneg _)).symm)
  have h3 := h2.inv (by simp [h0])
  rw [neg_zero, zero_div] at h3
  have h4 := h3.smul hf
  simp only [Pi.inv_apply, h0, inv_one, one_smul, zero_smul, add_zero] at h4
  exact h4

/-- A sum over blocks of decays is at most the block count times the lattice sum. -/
theorem sum_block_le' {R : ℕ} [NeZero R] {B : Finset (Site R R)} {a E : ℝ}
    (hE : ∀ o : Site R R, ∑ y, Real.exp (-a * siteDist o y) ≤ E) :
    ∑ y, ∑ z ∈ B, Real.exp (-a * siteDist y z) ≤ B.card * E := by
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) (hE z)
  rw [Bg.PathGeometry.dist_comm]

/-- A linear map bounded on unit vectors at one slot is bounded in the norm at that slot. -/
theorem abs_single_le' {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (L : (X → Amb n) →L[ℝ] ℝ) (x : X) (h : Amb n) {C : ℝ}
    (hL : ∀ v : Amb n, ‖v‖ ≤ 1 → |L (Pi.single x v)| ≤ C) :
    |L (Pi.single x h)| ≤ C * ‖h‖ := by
  by_cases h0 : h = 0
  · rw [h0, Pi.single_zero, map_zero, abs_zero, norm_zero, mul_zero]
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  have e : h = ‖h‖ • hat h := by
    rw [hat, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have h1 := hL (hat h) (norm_hat h0).le
  conv_lhs => rw [e]
  rw [Pi.single_smul, map_smul, smul_eq_mul, abs_mul, abs_of_pos hn, mul_comm C]
  exact mul_le_mul_of_nonneg_left h1 hn.le

theorem jet_one {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Config X n → E) (q : Config X n) (x : X)
    (v : Amb n) :
    jet U q ![x] ![v]
      = fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb n)) (Pi.single x v) := by
  unfold jet
  rw [iteratedFDeriv_one_apply]
  rfl

/-- The bounds of the first jets of the data of a pinned density. -/
structure Jets (g : Grid) (d : ℕ) (F : Frozen g (d + 1)) where
  K : Matrix g.X g.X ℝ
  CK : ℝ
  κ : ℝ
  M₀ : ℝ
  M' : ℝ
  A : ℝ
  α : ℝ
  CZ : ℝ
  χ : ℝ
  cz : ℝ
  symm : K.transpose = K
  CK_nonneg : 0 ≤ CK
  κ_pos : 0 < κ
  M₀_nonneg : 0 ≤ M₀
  M'_nonneg : 0 ≤ M'
  A_nonneg : 0 ≤ A
  α_pos : 0 < α
  CZ_nonneg : 0 ≤ CZ
  χ_pos : 0 < χ
  cz_nonneg : 0 ≤ cz
  b_nonneg : 0 ≤ F.b
  ζ_nonneg : 0 ≤ F.t.ζ
  ζ_le : F.t.ζ ≤ 1
  decay : ∀ x y, |K x y| ≤ CK * Real.exp (-κ * siteDist x y)
  rem : ∀ q ∈ (chart F.t.τ : Set (Config g.X (d + 1))), ∀ x (v : Amb (d + 1)), ‖v‖ ≤ 1 →
    |jet (remainder K F.U) q ![x] ![v]| ≤ M₀
  remLocal : ∀ q ∈ (chart F.t.τ : Set (Config g.X (d + 1))),
    ∀ q' ∈ (chart F.t.τ : Set (Config g.X (d + 1))), ∀ x (v : Amb (d + 1)), ‖v‖ ≤ 1 →
    ∀ l : ℕ, (∀ z, siteDist z x ≤ l → q z = q' z) →
      |jet (remainder K F.U) q ![x] ![v] - jet (remainder K F.U) q' ![x] ![v]|
        ≤ M' * Real.exp (-κ * l)
  centre : ∀ V ∈ (chart (4 * F.t.τ) : Set (Config g.Y (d + 1))), ∀ x Y (v : Amb (d + 1)),
    ‖v‖ ≤ 1 → ‖jet (fun W => (F.S W x : Amb (d + 1))) V ![Y] ![v]‖
      ≤ A * Real.exp (-α * siteDist (g.index x) Y)
  zed : ∀ r ∈ (chart F.t.τ ×ˢ chart (4 * F.t.τ) :
      Set (Config g.X (d + 1) × Config g.Y (d + 1))), ∀ z (v : Amb (d + 1)), ‖v‖ ≤ 1 →
    |jet ((fun r => Real.log (F.Z r)) ∘ splitState) (joinState r) ![z] ![v]| ≤ CZ
  zedLocal : ∀ r ∈ (chart F.t.τ ×ˢ chart (4 * F.t.τ) :
      Set (Config g.X (d + 1) × Config g.Y (d + 1))),
    ∀ r' ∈ (chart F.t.τ ×ˢ chart (4 * F.t.τ) :
      Set (Config g.X (d + 1) × Config g.Y (d + 1))),
    ∀ z (v : Amb (d + 1)), ‖v‖ ≤ 1 → ∀ l : ℕ,
      (∀ j, siteDist (blockLabel g j) (blockLabel g z) ≤ l → joinState r j = joinState r' j) →
      |jet ((fun r => Real.log (F.Z r)) ∘ splitState) (joinState r) ![z] ![v]
        - jet ((fun r => Real.log (F.Z r)) ∘ splitState) (joinState r') ![z] ![v]|
        ≤ cz * Real.exp (-χ * l)
  P : ℝ
  P_nonneg : 0 ≤ P
  pen : ∀ s ∈ Icc (0 : ℝ) 2, |deriv (penaltyAt F.t (F.t.kpen * F.t.δ)) s| ≤ P

variable {F : Frozen g (d + 1)} {B : Finset g.Y} {V' w : g.Y → Amb (d + 1)} {I : Set ℝ}

/-- The first derivative of the incoming energy along one tangent spin. -/
private theorem fderiv_energy (hF : F.Smooth) (J : Jets g d F) {q : Config g.X (d + 1)}
    (hq : q ∈ (chart F.t.τ : Set (Config g.X (d + 1)))) (x : g.X) {h : Amb (d + 1)}
    (ho : ⟪(q x : Amb (d + 1)), h⟫ = 0) :
    fderiv ℝ (normalizedExtension F.U) (fun x => (q x : Amb (d + 1))) (Pi.single x h)
      = (∑ y, J.K x y * ⟪(q y : Amb (d + 1)), h⟫)
        + fderiv ℝ (normalizedExtension (remainder J.K F.U)) (fun x => (q x : Amb (d + 1)))
          (Pi.single x h) := by
  set v : g.X → Amb (d + 1) := fun x => (q x : Amb (d + 1)) with hv
  have hv1 : ∀ x, ‖v x‖ = 1 := fun x => norm_eq_of_mem_sphere (q x)
  have hvne : ∀ x, v x ≠ 0 := coe_nonzero q
  let Q : (g.X → Amb (d + 1)) → ℝ := fun u => (∑ x, ∑ y, J.K x y * ⟪hat (u x), hat (u y)⟫) / 2
  have hmem : v ∈ ambientChart (chart F.t.τ : Set (Config g.X (d + 1))) :=
    (mem_ambientChart_iff hvne).2 (by rw [show units v hvne = q from units_coe q]; exact hq)
  have hUd : DifferentiableAt ℝ (normalizedExtension F.U) v :=
    (hF.U.contDiffAt ((isOpen_ambientChart_chart _).mem_nhds hmem)).differentiableAt one_ne_zero
  have hQd : DifferentiableAt ℝ Q v := by
    refine ContDiffAt.differentiableAt (n := 1) ?_ one_ne_zero
    refine (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ => ?_).div_const 2
    exact contDiffAt_const.mul (ContDiffAt.inner ℝ
      (contDiffAt_hat_comp (contDiffAt_pi.1 contDiffAt_id x) (hvne x))
      (contDiffAt_hat_comp (contDiffAt_pi.1 contDiffAt_id y) (hvne y)))
  have heq : normalizedExtension (remainder J.K F.U) =ᶠ[𝓝 v]
      fun u => normalizedExtension F.U u - Q u := by
    filter_upwards [isOpen_nonzero.mem_nhds hvne] with u hu
    rw [normalizedExtension_units _ hu, normalizedExtension_units _ hu]
    rfl
  have hrem : fderiv ℝ (normalizedExtension (remainder J.K F.U)) v
      = fderiv ℝ (normalizedExtension F.U) v - fderiv ℝ Q v := by
    rw [heq.fderiv_eq]
    exact fderiv_sub hUd hQd
  have hQ : fderiv ℝ Q v (Pi.single x h) = ∑ y, J.K x y * ⟪(q y : Amb (d + 1)), h⟫ := by
    set k : g.X → Amb (d + 1) := Pi.single x h with hk
    have hko : ∀ z, ⟪v z, k z⟫ = 0 := by
      intro z
      by_cases hz : z = x
      · subst hz
        rw [hk, Pi.single_eq_same]
        exact ho
      · rw [hk, Pi.single_eq_of_ne hz, inner_zero_right]
    have hl : HasDerivAt (fun τ : ℝ => v + τ • k) k 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add v
    have h0 : v + (0 : ℝ) • k = v := by rw [zero_smul, add_zero]
    have h1 : HasDerivAt (fun τ : ℝ => Q (v + τ • k)) (fderiv ℝ Q v k) 0 := by
      have h : HasFDerivAt Q (fderiv ℝ Q v) (v + (0 : ℝ) • k) := by
        rw [h0]
        exact hQd.hasFDerivAt
      exact h.comp_hasDerivAt 0 hl
    have hh : ∀ z, HasDerivAt (fun τ : ℝ => hat ((v + τ • k) z)) (k z) 0 := by
      intro z
      refine hasDerivAt_hat_curve (hasDerivAt_pi.1 hl z) ?_ ?_
      · rw [h0]
        exact hv1 z
      · rw [h0]
        exact hko z
    have h2 : HasDerivAt (fun τ : ℝ => Q (v + τ • k))
        ((∑ a, ∑ b, J.K a b * (⟪v a, k b⟫ + ⟪k a, v b⟫)) / 2) 0 := by
      refine (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_).div_const 2
      have h := ((hh a).inner ℝ (hh b)).const_mul (J.K a b)
      rw [h0, hat_of_unit (hv1 a), hat_of_unit (hv1 b)] at h
      exact h
    rw [h1.unique h2]
    have hsym : ∀ a b, J.K a b = J.K b a := fun a b => by
      conv_lhs => rw [← J.symm]
      rfl
    have hsum : ∀ f : g.X → Amb (d + 1), (∀ z, z ≠ x → f z = 0) →
        ∑ a, ∑ b, J.K a b * ⟪v a, f b⟫ = ∑ y, J.K x y * ⟪v y, f x⟫ := by
      intro f hf
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single x, hsym]
      · intro b _ hb
        rw [hf b hb, inner_zero_right, mul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    have hk0 : ∀ z, z ≠ x → k z = 0 := fun z hz => Pi.single_eq_of_ne hz _
    have h3 : ∑ a, ∑ b, J.K a b * ⟪k a, v b⟫ = ∑ a, ∑ b, J.K a b * ⟪v a, k b⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsym, real_inner_comm]
    have h4 : k x = h := Pi.single_eq_same _ _
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h3, hsum k hk0, h4]
    change (_ + _) / 2 = ∑ y, J.K x y * ⟪v y, h⟫
    ring
  rw [hrem]
  change _ = _ + (fderiv ℝ (normalizedExtension F.U) v (Pi.single x h)
    - fderiv ℝ Q v (Pi.single x h))
  rw [hQ]
  ring

theorem abs_energy_le (hF : F.Smooth) (J : Jets g d F) {E : ℝ}
    (hE : ∀ o : g.X, ∑ y, Real.exp (-J.κ * siteDist o y) ≤ E) {q : Config g.X (d + 1)}
    (hq : q ∈ (chart F.t.τ : Set (Config g.X (d + 1)))) (x : g.X) {h : Amb (d + 1)}
    (ho : ⟪(q x : Amb (d + 1)), h⟫ = 0) :
    |fderiv ℝ (normalizedExtension F.U) (fun x => (q x : Amb (d + 1))) (Pi.single x h)|
      ≤ (J.CK * E + J.M₀) * ‖h‖ := by
  rw [fderiv_energy hF J hq x ho, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ y, |J.K x y * ⟪(q y : Amb (d + 1)), h⟫|
        ≤ (J.CK * Real.exp (-J.κ * siteDist x y)) * ‖h‖ := by
      intro y
      rw [abs_mul]
      refine mul_le_mul (J.decay x y) ?_ (abs_nonneg _)
        (mul_nonneg J.CK_nonneg (Real.exp_nonneg _))
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_eq_of_mem_sphere (q y), one_mul]
    refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE x) J.CK_nonneg)
      (norm_nonneg _)
  · refine abs_single_le' _ x h fun v hv => ?_
    rw [← jet_one]
    exact J.rem q hq x v hv

theorem abs_energy_sub_le (hF : F.Smooth) (J : Jets g d F) (S : Finset g.X)
    {q q' : Config g.X (d + 1)}
    (hq : q ∈ (chart F.t.τ : Set (Config g.X (d + 1))))
    (hq' : q' ∈ (chart F.t.τ : Set (Config g.X (d + 1))))
    (hqq : ∀ z ∉ S, q z = q' z) {x : g.X} (hx : x ∉ S) {h : Amb (d + 1)}
    (ho : ⟪(q x : Amb (d + 1)), h⟫ = 0) :
    |fderiv ℝ (normalizedExtension F.U) (fun x => (q x : Amb (d + 1))) (Pi.single x h)
        - fderiv ℝ (normalizedExtension F.U) (fun x => (q' x : Amb (d + 1))) (Pi.single x h)|
      ≤ (2 * J.CK + J.M' * Real.exp J.κ)
        * (∑ y ∈ S, Real.exp (-J.κ * siteDist x y)) * ‖h‖ := by
  have ho' : ⟪(q' x : Amb (d + 1)), h⟫ = 0 := by
    rw [← hqq x hx]
    exact ho
  rw [fderiv_energy hF J hq x ho, fderiv_energy hF J hq' x ho', add_sub_add_comm,
    ← Finset.sum_sub_distrib]
  set T := ∑ y ∈ S, Real.exp (-J.κ * siteDist x y) with hT
  have hA : |∑ y, (J.K x y * ⟪(q y : Amb (d + 1)), h⟫ - J.K x y * ⟪(q' y : Amb (d + 1)), h⟫)|
      ≤ 2 * J.CK * T * ‖h‖ := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun y _ hy => by rw [hqq y hy, sub_self]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_sub, ← inner_sub_left, abs_mul]
    have h1 : |⟪(q y : Amb (d + 1)) - (q' y : Amb (d + 1)), h⟫| ≤ 2 * ‖h‖ := by
      refine (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (norm_sub_le _ _).trans ?_
      rw [norm_eq_of_mem_sphere (q y), norm_eq_of_mem_sphere (q' y)]
      norm_num
    refine (mul_le_mul (J.decay x y) h1 (abs_nonneg _)
      (mul_nonneg J.CK_nonneg (Real.exp_nonneg _))).trans (le_of_eq ?_)
    ring
  have hB : |fderiv ℝ (normalizedExtension (remainder J.K F.U))
          (fun x => (q x : Amb (d + 1))) (Pi.single x h)
        - fderiv ℝ (normalizedExtension (remainder J.K F.U))
          (fun x => (q' x : Amb (d + 1))) (Pi.single x h)|
      ≤ J.M' * Real.exp J.κ * T * ‖h‖ := by
    refine abs_single_le' (fderiv ℝ (normalizedExtension (remainder J.K F.U))
      (fun x => (q x : Amb (d + 1))) - fderiv ℝ (normalizedExtension (remainder J.K F.U))
      (fun x => (q' x : Amb (d + 1)))) x h fun v hv => ?_
    rw [sub_apply, ← jet_one, ← jet_one]
    have hM := J.M'_nonneg
    by_cases hS : S = ∅
    · have : q = q' := funext fun z => hqq z (by rw [hS]; exact Finset.notMem_empty z)
      rw [this, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hM (Real.exp_nonneg _))
        (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
    obtain ⟨z, hz, hmin⟩ := S.exists_min_image (fun z => siteDist z x)
      (Finset.nonempty_iff_ne_empty.2 hS)
    have hd : 1 ≤ siteDist z x := by
      by_contra hc
      have h0 : siteDist z x = 0 := by omega
      have : z = x := by
        unfold siteDist at h0
        obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 h0
        rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at h1 h2
        exact Prod.ext h1 h2
      exact hx (this ▸ hz)
    refine (J.remLocal q hq q' hq' x v hv (siteDist z x - 1) fun y hy => ?_).trans ?_
    · refine hqq y fun hyS => ?_
      have := hmin y hyS
      omega
    have h1 : Real.exp (-J.κ * ((siteDist z x - 1 : ℕ) : ℝ))
        = Real.exp J.κ * Real.exp (-J.κ * siteDist x z) := by
      rw [← Real.exp_add, Nat.cast_sub hd, Bg.PathGeometry.dist_comm x z]
      push_cast
      ring_nf
    rw [h1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM (Real.exp_nonneg _))
    exact Finset.single_le_sum (f := fun y => Real.exp (-J.κ * siteDist x y))
      (fun _ _ => Real.exp_nonneg _) hz
  refine (abs_add_le _ _).trans ((add_le_add hA hB).trans (le_of_eq ?_))
  ring

end SigmaModel.CalCancelFirstDerivative

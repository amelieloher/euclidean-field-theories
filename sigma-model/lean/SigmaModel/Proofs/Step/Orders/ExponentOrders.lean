module

public import SigmaModel.Proofs.Step.Orders.FieldOrders

/-! Each additive exponent begins at degree four after multiplication by g² (L1949–L1958). -/

public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction ObsFold ExactKernel PolynomialSums ObsEnergy

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X']
variable {I : FormalInput X X'} (h : ExactJets I)

private theorem grad_mass {G : Type} [AddCommGroup G] (T : Periods G) (e : EdgeOf G) :
    ∑' x, gradKer T.step e x = 0 := by
  unfold gradKer
  have hs (y : G) : Summable (fun x => if x = y then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {y}) (by simp)
  rw [(hs _).tsum_sub (hs _)]
  simp [tsum_ite_eq]

private theorem row_mass {G : Type} [AddCommGroup G] (T : Periods G) (c₀ : ℝ)
    {E : EdgeOf G → EdgeOf G → ℝ} (hE : AbsBound E) (r : RowOf G) :
    ∑' x, rowKer T.step c₀ E r x = 0 := by
  unfold rowKer
  by_cases hr : r.1 = 0
  · simp [hr, tsum_mul_left, grad_mass]
  · simp only [hr, ite_false, kerMul]
    have hG := AbsBound.of_weighted (a := 0) le_rfl (fun _ _ => dist_nonneg T _ _)
      (grad_bound T (a := 0) le_rfl)
    have hs : Summable (Function.uncurry (fun (e : EdgeOf G) (x : G) =>
        E r.2 e * gradKer T.step e x)) := by
      apply Summable.of_norm
      simpa only [Function.uncurry, norm_mul] using hE.rowProduct hG r.2
    have hc := hs.tsum_comm
    calc
      (∑' x : G, ∑' e : EdgeOf G, E r.2 e * gradKer T.step e x) =
          ∑' e : EdgeOf G, ∑' x : G, E r.2 e * gradKer T.step e x :=
        hc
      _ = 0 := by simp [tsum_mul_left, grad_mass]

include h

private theorem dual_tangent (r : RowOf X') : TangentStart (I.dual r) := by
  obtain ⟨B,hB⟩ := h.small
  have hr := AbsBound.of_weighted le_rfl (fun _ _ => dist_nonneg I.coarse _ _) hB.root'
  have hm : ∑' Y, I.rows' r Y = 0 := row_mass I.coarse I.c₀ hr r
  have h0 (Y : X') (a : Leg X X') : PowerSeries.coeff 0 (outSpin Y a) =
      MvPowerSeries.C (if a = .pole then (1 : ℝ) else 0) := by
    rw [outSpin_zero]
    split_ifs <;> simp
  refine ⟨fun a => (starts_one_iff _).mpr ?_, ?_⟩
  · change PowerSeries.coeff 0 (kerVec I.rows' outSpin r a) = 0
    rw [coeff_kerVec_const _ _ _ _ h0]
    split_ifs <;> simp [hm]
  · change poleContract (fun a =>
      PowerSeries.coeff 1 (kerVec I.rows' outSpin r a)) = 0
    simp only [kerVec_outer _ _ _ 1 outSpin_first, kerMul_one_right]
    exact poleContract_outer _ _

private theorem cross_starts (r : RowOf X') : Starts 4 (I.crossTerm r) := by
  rw [h.exactData.crossEq]
  have hu := dual_tangent h r
  have hv := normal_ker I.rows' (block_normal h) r
  exact starts_dot_four _ _ hu.starts hv.starts hv.normal hu.tangent

private theorem full_abs : AbsBound I.full := by
  obtain ⟨B,hB⟩ := h.small
  have hh := (input_kernel_bounds I le_rfl hB).2.2.2.1
  have he : kerT (kerT I.full) = I.full := rfl
  rw [← he]
  exact hh.transpose

private theorem affine_tangent (r : RowOf X ⊕ X') :
    TangentStart (kerVec I.full I.chart r + I.offset r) :=
  tangent_add (tangent_ker (full_abs h) (chart_uniform h) (chart_tangent h) r)
    (offset_tangent h r)

omit h in
private theorem full_coarse_chart (Y : X') :
    kerVec I.full I.chart (Sum.inr Y) = -kerVec I.ops.avg I.chart Y := by
  funext a
  ext j m
  simp [kerVec_coeff, FormalInput.full, neg_mul, tsum_neg]

private theorem physical_difference (r : RowOf X ⊕ X') :
    NormalStart (I.physical r - (kerVec I.full I.chart r + I.offset r)) := by
  let δ := fun x => I.fineSpin x - I.ref x - I.chart x
  have hr : UniformVec I.ref := uniform_vec_reindex uniform_outSpin I.parent
  have hc := chart_uniform h
  have hf := h.exactData.spin
  have hn : ∀ x, NormalStart (δ x) := spin_normal h
  cases r with
  | inl r =>
    have he : I.physical (Sum.inl r) -
        (kerVec I.full I.chart (Sum.inl r) + I.offset (Sum.inl r)) =
        kerVec I.rows δ r := by
      unfold FormalInput.physical FormalInput.offset FormalInput.physicalAt
      simp only [Sum.elim_inl]
      change kerVec I.rows I.fineSpin r - I.carry (Sum.inl r) -
        (kerVec I.rows I.chart r + (kerVec I.rows I.ref r - I.carry (Sum.inl r))) = _
      unfold δ
      rw [kerVec_sub h.exactData.rows (uniform_vec_sub hf hr) hc,
        kerVec_sub h.exactData.rows hf hr]
      change _ = kerVec I.rows I.fineSpin r - kerVec I.rows I.ref r - kerVec I.rows I.chart r
      abel
    rw [he]
    exact normal_ker I.rows hn r
  | inr Y =>
    have he : I.physical (Sum.inr Y) -
        (kerVec I.full I.chart (Sum.inr Y) + I.offset (Sum.inr Y)) =
        (I.blockMean Y - I.blockDir Y) - kerVec I.ops.avg δ Y := by
      rw [full_coarse_chart]
      unfold FormalInput.physical FormalInput.offset FormalInput.physicalAt
      simp only [Sum.elim_inr]
      unfold δ
      rw [kerVec_sub h.exactData.avg (uniform_vec_sub hf hr) hc,
        kerVec_sub h.exactData.avg hf hr]
      change _ = (I.blockMean Y - I.blockDir Y) -
        (kerVec I.ops.avg I.fineSpin Y - kerVec I.ops.avg I.ref Y - kerVec I.ops.avg I.chart Y)
      rw [avg_ref h Y]
      change _ = (kerVec I.ops.avg I.fineSpin Y - I.blockDir Y) -
        (kerVec I.ops.avg I.fineSpin Y - outSpin Y - kerVec I.ops.avg I.chart Y)
      abel
    rw [he]
    exact normal_sub (block_normal h Y) (normal_ker I.ops.avg hn Y)

omit h [AddCommGroup X] [AddCommGroup X'] in
private theorem normal_tangent {U : FormalVec X X'} (hU : NormalStart U) :
    TangentStart U := by
  refine ⟨fun a => starts_mono (hU.starts a) (by decide), ?_⟩
  have he (a : Leg X X') : PowerSeries.coeff 1 (U a) = 0 :=
    hU.starts a 1 (by decide)
  simp [he, poleContract, gramSum_zero]

private theorem squares_starts (r : RowOf X ⊕ X') :
    Starts 4 (formalDot (I.physical r) (I.physical r) -
      formalDot (kerVec I.full I.chart r + I.offset r)
        (kerVec I.full I.chart r + I.offset r) +
      formalDot (I.residual r) (I.residual r)) := by
  apply starts_add
  · rw [formalDot_square_sub]
    let U := I.physical r
    let V := kerVec I.full I.chart r + I.offset r
    have hv : TangentStart V := affine_tangent h r
    have hd : NormalStart (U - V) := physical_difference h r
    have hu : TangentStart U := by
      rw [← sub_add_cancel U V]
      exact tangent_add (normal_tangent hd) hv
    have hsum := tangent_add hu hv
    exact starts_dot_four _ _ hsum.starts hd.starts hd.normal hsum.tangent
  · exact starts_dot (residual_starts h r) (residual_starts h r)

omit h in
private theorem radial_starts (x y : X) : Starts 2 (I.radial x y) := by
  have hr (a : Leg X X') : Starts 1 ((I.ref x - I.ref y) a) := by
    rw [starts_one_iff]
    rw [Pi.sub_apply, map_sub]
    change PowerSeries.coeff 0 (outSpin (I.parent x) a) -
      PowerSeries.coeff 0 (outSpin (I.parent y) a) = 0
    rw [outSpin_zero, outSpin_zero, sub_self]
  exact starts_smul (starts_dot hr hr) _

omit h in
private theorem covRadial_starts (x y : X) : Starts 2 (I.covRadial x y) :=
  starts_tsum fun z => starts_smul (radial_starts (I := I) z y) _

omit h in
private theorem aligned_dot_starts (U : FormalVec X X') (hu : TangentStart U) (x : X) :
    Starts 2 (formalDot (I.ref x) U) := by
  rw [starts_two_iff]
  refine ⟨dot_zero_right (fun a => hu.starts a 0 (by decide)), ?_⟩
  have h0 (a : Leg X X') : PowerSeries.coeff 0 (I.ref x a) =
      if a = .pole then 1 else 0 := outSpin_zero (I.parent x) a
  rw [formalDot_comm, dot_first_aligned U _ hu.starts h0]
  exact hu.tangent

omit h in
private theorem mixed_starts (U : X → FormalVec X X') (ht : ∀ x, TangentStart (U x))
    (w : X) : Starts 2 (I.mixed U w) :=
  starts_tsum fun x => starts_smul (aligned_dot_starts (I := I) _ (ht x) w) _

omit h in
private theorem tangentForm_starts (U : X → FormalVec X X')
    (ht : ∀ x, TangentStart (U x)) (x : X) : Starts 4 (I.tangentForm U x) := by
  unfold FormalInput.tangentForm
  apply starts_tsum
  intro w
  apply starts_mul (l := 2) (starts_smul (aligned_dot_starts (I := I) _ (ht x) w) _)
  apply starts_tsum
  intro z
  apply starts_sub (starts_smul (mixed_starts U ht z) _)
  apply starts_tsum
  intro w'
  exact starts_mono (starts_mul (covRadial_starts (I := I) w w')
    (starts_smul (mixed_starts U ht z) _)) (by decide)

private theorem poly_starts (Y : X') :
    Starts 4 (∑ p ∈ polyOrders, (formalG : Formal X X') ^ (2 + 2 * p.1 - 2 * p.2) *
      formalSum (fun o => I.siteWeight Y o • formalSum
        (fun r : Fin p.2 → Site 0 0 × Site 0 0 => I.poly p.1 p.2 r • I.polyAt o r))) := by
  apply starts_sum
  intro p hp
  have hk : 4 ≤ (2 + 2 * p.1 - 2 * p.2) * 1 + 2 * p.2 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  apply starts_mono _ hk
  apply starts_mul (starts_pow starts_G _)
  apply starts_tsum
  intro o
  apply starts_smul
  apply starts_tsum
  intro r
  exact starts_smul (polyAt_jet I h.spin0 h.spin1 o r).1 _

/-- The first four coefficients of the regular formal exponent vanish at every origin. -/
theorem exponent_starts (Y : X') : Starts 4 (I.exponentAt Y) := by
  unfold FormalInput.exponentAt
  apply starts_sub
  · apply starts_add
    · apply starts_sub
      · apply starts_sub
        · apply starts_sub
          · apply starts_sub
            · apply starts_mul (l := 2) (starts_pow starts_G 2)
              apply starts_tsum
              intro x
              have ht := (chart_tangent h x).starts
              exact starts_smul (starts_halfLog (starts_dot ht ht)) _
            · apply starts_tsum
              intro f
              rw [h.exactData.defectEq, add_zero]
              exact starts_smul (cross_starts h f) _
          · apply starts_tsum
            intro k
            rw [h.exactData.normalEq, smul_zero]
            exact starts_zero _
        · exact poly_starts h Y
      · apply starts_smul
        exact starts_tsum fun r => starts_smul (squares_starts h r) _
    · apply starts_smul
      apply starts_mul (l := 2) (starts_pow starts_G 2)
      apply starts_tsum
      intro x
      apply starts_smul
      apply starts_sub (covRadial_starts x x)
      apply starts_smul
      apply starts_tsum
      intro z
      exact starts_mono (starts_mul (covRadial_starts x z) (covRadial_starts z x)) (by decide)
  · apply starts_smul
    exact starts_tsum fun y => starts_smul (starts_sub
      (tangentForm_starts I.chart (chart_tangent h) y)
      (tangentForm_starts I.mean (mean_tangent h) y)) _

end SigmaModel.FormalOrders

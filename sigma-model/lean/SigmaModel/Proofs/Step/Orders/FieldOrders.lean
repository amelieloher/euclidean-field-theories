module

public import SigmaModel.Proofs.Step.Orders.ExactJets
public import SigmaModel.Proofs.Step.Orders.PoleKernel
public import SigmaModel.Proofs.Step.FormalContraction.RelativePoly

/-! Aligned fields and normal second-order differences (L1949–L1957). -/

public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction ObsFold ExactKernel PolynomialSums

variable {X X' : Type}

/-- Zero constant coefficient and tangent linear coefficient. -/
structure TangentStart (U : FormalVec X X') : Prop where
  starts : ∀ a, Starts 1 (U a)
  tangent : poleContract (fun a => PowerSeries.coeff 1 (U a)) = 0

/-- Zero constant and linear coefficients and a normal quadratic coefficient. -/
structure NormalStart (U : FormalVec X X') : Prop where
  starts : ∀ a, Starts 2 (U a)
  normal : ∀ a, a ≠ .pole → PowerSeries.coeff 2 (U a) = 0

theorem tangent_add {U V : FormalVec X X'} (hu : TangentStart U) (hv : TangentStart V) :
    TangentStart (U + V) := by
  refine ⟨fun a => starts_add (hu.starts a) (hv.starts a), ?_⟩
  change poleContract (fun a => PowerSeries.coeff 1 (U a + V a)) = 0
  simp only [map_add]
  change poleContract ((fun a => PowerSeries.coeff 1 (U a)) +
    (fun a => PowerSeries.coeff 1 (V a))) = 0
  rw [poleContract_add, hu.tangent, hv.tangent, add_zero]

theorem tangent_ker {A B : Type} {K : A → B → ℝ} {U : B → FormalVec X X'}
    (hK : AbsBound K) (hU : UniformVec U) (ht : ∀ b, TangentStart (U b)) (x : A) :
    TangentStart (kerVec K U x) :=
  ⟨starts_ker K (fun b => (ht b).starts) x,
    poleContract_kernel_zero hK hU x 1 (fun b => (ht b).tangent)⟩

theorem normal_sub {U V : FormalVec X X'} (hu : NormalStart U) (hv : NormalStart V) :
    NormalStart (U - V) := by
  refine ⟨fun a => starts_sub (hu.starts a) (hv.starts a), ?_⟩
  intro a ha
  simp [hu.normal a ha, hv.normal a ha]

theorem normal_ker {A B : Type} (K : A → B → ℝ) {U : B → FormalVec X X'}
    (ht : ∀ b, NormalStart (U b)) (x : A) : NormalStart (kerVec K U x) :=
  ⟨starts_ker K (fun b => (ht b).starts) x, fun a ha => by
    simp [kerVec, coeff_formalSum, fun b => (ht b).normal a ha, gramSum_zero]⟩

theorem normal_scalar {F : Formal X X'} {U : FormalVec X X'} (hF : Starts 2 F)
    (hU : ∀ a, PowerSeries.coeff 0 (U a) = if a = .pole then 1 else 0) :
    NormalStart (F • U) := by
  refine ⟨fun a => starts_mul hF (starts_any (U a)), ?_⟩
  intro a ha
  change PowerSeries.coeff 2 (F * U a) = 0
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide]
  simp [hF 0 (by decide), hF 1 (by decide), hU a, ha]

variable [AddCommGroup X] [AddCommGroup X']
variable {I : FormalInput X X'} (h : ExactJets I)
include h

theorem mean_tangent (x : X) : TangentStart (I.mean x) := by
  refine ⟨fun a => (starts_one_iff _).mpr (h.mean0 x a), ?_⟩
  simp only [h.mean1]
  exact poleContract_outer _ _

theorem offset_tangent (r : RowOf X ⊕ X') : TangentStart (I.offset r) := by
  refine ⟨fun a => (starts_one_iff _).mpr (h.offset0 r a), ?_⟩
  simp only [h.offset1]
  exact poleContract_outer _ _

private theorem chart_zero (x : X) (a : Leg X X') :
    PowerSeries.coeff 0 (I.chart x a) = 0 := by
  change PowerSeries.coeff 0 (I.mean x a +
    formalG * formalTang (I.ref x) (legVec (.noise x)) a) = 0
  rw [map_add, h.mean0, coeff_g_mul_zero, add_zero]

omit h in
private theorem chart_one (x : X) (a : Leg X X') :
    PowerSeries.coeff 1 (I.chart x a) =
      PowerSeries.coeff 1 (I.mean x a) + projectedNoise x a := by
  change PowerSeries.coeff 1 (I.mean x a +
    formalG * formalTang (I.ref x) (legVec (.noise x)) a) = _
  have h0 (a : Leg X X') : PowerSeries.coeff 0 (I.ref x a) =
      if a = .pole then 1 else 0 := outSpin_zero (I.parent x) a
  rw [map_add, coeff_g_mul_one, tang_noise_zero _ _ h0]

theorem chart_tangent (x : X) : TangentStart (I.chart x) := by
  refine ⟨fun a => (starts_one_iff _).mpr (chart_zero h x a), ?_⟩
  simp only [chart_one]
  change poleContract ((fun a => PowerSeries.coeff 1 (I.mean x a)) + projectedNoise x) = 0
  rw [poleContract_add, (mean_tangent h x).tangent, poleContract_projected, add_zero]

theorem spin_tangent (x : X) :
    poleContract (fun a => PowerSeries.coeff 1 (I.fineSpin x a)) = 0 := by
  simp only [h.spin1, spinFirst]
  change poleContract ((fun a => MvPowerSeries.C (outerCoeff I.ops.pred x a)) +
    projectedNoise x) = 0
  rw [poleContract_add, poleContract_outer, poleContract_projected, add_zero]

private theorem blockMean_zero (Y : X') (a : Leg X X') :
    PowerSeries.coeff 0 (I.blockMean Y a) = if a = .pole then 1 else 0 :=
  kerVec_pole _ _ h.mass h.spin0 Y a

private theorem blockMean_tangent (Y : X') :
    poleContract (fun a => PowerSeries.coeff 1 (I.blockMean Y a)) = 0 :=
  poleContract_kernel_zero h.exactData.avg h.exactData.spin Y 1 (spin_tangent h)

private theorem blockMean_norm (Y : X') :
    Starts 2 (1 - formalDot (I.blockMean Y) (I.blockMean Y)) := by
  rw [starts_two_iff]
  constructor
  · rw [map_sub, dot_zero_pole _ _ (blockMean_zero h Y) (blockMean_zero h Y)]
    simp
  · rw [map_sub, dot_aligned_first _ _ (blockMean_zero h Y) (blockMean_zero h Y)
      (blockMean_tangent h Y) (blockMean_tangent h Y)]
    simp [PowerSeries.coeff_one]

/-- The normalization difference is normal at its first possible order. -/
theorem block_normal (Y : X') : NormalStart (I.blockMean Y - I.blockDir Y) := by
  have hs := starts_invSqrt_sub_one (blockMean_norm h Y)
  have he : I.blockDir Y - I.blockMean Y =
      (formalInvSqrt (1 - formalDot (I.blockMean Y) (I.blockMean Y)) - 1) •
        I.blockMean Y := by
    funext a
    simp only [FormalInput.blockDir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, one_mul]
  have hz := normal_scalar hs (blockMean_zero h Y)
  rw [← he] at hz
  have hh : I.blockMean Y - I.blockDir Y =
      0 - (I.blockDir Y - I.blockMean Y) := by abel
  rw [hh]
  exact normal_sub ⟨fun a => starts_zero _, fun a _ => map_zero _⟩ hz

/-- The graph-chart correction to reference plus displacement is normal. -/
theorem spin_normal (x : X) : NormalStart (I.fineSpin x - I.ref x - I.chart x) := by
  have ht := (chart_tangent h x).starts
  have hz := starts_sqrt_sub_one (starts_dot ht ht)
  have he : I.fineSpin x - I.ref x - I.chart x =
      (formalSqrt (formalDot (I.chart x) (I.chart x)) - 1) • I.ref x := by
    funext a
    simp only [FormalInput.fineSpin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, sub_mul, one_mul]
    abel
  rw [he]
  exact normal_scalar hz (outSpin_zero (I.parent x))

theorem residual_starts (r : RowOf X ⊕ X') (a : Leg X X') :
    Starts 2 (I.residual r a) := by
  rw [starts_two_iff]
  refine ⟨?_, h.residual1 r a⟩
  change PowerSeries.coeff 0 (kerVec I.full I.mean r a + I.offset r a) = 0
  rw [map_add, coeff_kerVec_zero _ _ _ h.mean0, h.offset0, add_zero]

theorem avg_ref (Y : X') : kerVec I.ops.avg I.ref Y = outSpin Y := by
  funext a
  ext j m
  rw [kerVec_coeff]
  have he (x : X) : I.ops.avg Y x * MvPowerSeries.coeff m
      (PowerSeries.coeff j (I.ref x a)) =
      I.ops.avg Y x * MvPowerSeries.coeff m (PowerSeries.coeff j (outSpin Y a)) := by
    by_cases hx : I.parent x = Y
    · simp [FormalInput.ref, hx]
    · simp [h.avgSupported Y x hx]
  simp only [he, tsum_mul_right, (h.mass Y).tsum_eq, one_mul]

/-- Uniform coefficient bounds for chart vectors, used in the kernel algebra. -/
theorem chart_uniform : UniformVec I.chart := by
  obtain ⟨B,hB⟩ := h.small
  obtain ⟨hr, hr', hM, hfull, hC⟩ := input_kernel_bounds I le_rfl hB
  have href : UniformVec I.ref := uniform_vec_reindex uniform_outSpin I.parent
  have hdual : UniformVec I.dual := uniform_kernel hr' uniform_outSpin
  have hcarry : UniformVec I.carry := uniform_kernel hM hdual
  have hoff : UniformVec I.offset := by
    unfold FormalInput.offset FormalInput.physicalAt
    apply uniform_vec_sub _ hcarry
    intro j m
    obtain ⟨C, hC, hc⟩ := uniform_kernel hr href j m
    refine ⟨C, hC, ?_⟩
    rintro ⟨r,a⟩
    cases r with
    | inl r => exact hc (r,a)
    | inr Y => simpa using hC
  have hmean : UniformVec I.mean := uniform_vec_neg (uniform_tang href
    (uniform_kernel hC (uniform_tang href (uniform_kernel hfull hoff))))
  exact uniform_vec_add hmean
    (uniform_vec_smul (uniform_const formalG) (uniform_tang href (uniform_legVec Leg.noise)))

end SigmaModel.FormalOrders

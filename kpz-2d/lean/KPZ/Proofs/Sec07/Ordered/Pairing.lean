module

public import KPZ.Statements.Sec07.OrderedMatrix
public import KPZ.Statements.Foundations.MeasurementIntegrals

/-! Pairing formulas for the ordered action, with the two endpoint maps explicit. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.OrderedProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure Height}

/-- The entries of the action with endpoints (X,Y) and increment (I). -/
structure Entries (P : Measure Ω) (μ : Measure Height) (X Y : Ω → Height)
    (I : Ω → ℝ) where
  minus : Lp ℝ 2 μ
  plus : Lp ℝ 2 μ
  transition : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ
  minus_pair : ∀ g : Lp ℝ 2 μ, ⟪g, minus⟫_ℝ = ∫ ω, g (X ω) * I ω ∂P
  plus_pair : ∀ g : Lp ℝ 2 μ, ⟪plus, g⟫_ℝ = ∫ ω, I ω * g (Y ω) ∂P
  transition_pair : ∀ f g : Lp ℝ 2 μ,
    ⟪f, transition g⟫_ℝ = ∫ ω, f (X ω) * g (Y ω) ∂P

/-- The ordered action built from its entries. -/
def Entries.action {X Y : Ω → Height} {I : Ω → ℝ} (e : Entries P μ X Y I)
    (z : OrderedMatrixSpace μ) : OrderedMatrixSpace μ :=
  (z.1 + ⟪e.plus, z.2.1⟫_ℝ + (∫ ω, I ω ^ 2 ∂P) / 2 * z.2.2,
    e.transition z.2.1 + z.2.2 • e.minus, z.2.2)

theorem realLp_inner_eq_integral {A : Type} [MeasurableSpace A] {ν : Measure A}
    (f g : Lp ℝ 2 ν) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂ν := by
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]

theorem integrable_mul_of_memLp_two {A : Type} [MeasurableSpace A] {ν : Measure A}
    {f g : A → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun x => f x * g x) ν := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  apply hi.congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

theorem entries_exists [IsProbabilityMeasure P] (h : Foundations.ConditionalPredictionLp.Stmt)
    {X Y : Ω → Height} {I : Ω → ℝ} (hX : MeasurePreserving X P μ)
    (hY : MeasurePreserving Y P μ) (hI : MemLp I 2 P) :
    Nonempty (Entries P μ X Y I) := by
  obtain ⟨B_X, _, hBX⟩ := h Ω Height P μ X hX
  obtain ⟨B_Y, _, hBY⟩ := h Ω Height P μ Y hY
  let i := hI.toLp I
  let T := B_X.toLinearMap.comp (Lp.compMeasurePreservingₗ ℝ Y hY)
  refine ⟨⟨B_X i, B_Y i, T, ?_, ?_, ?_⟩⟩
  · intro g
    rw [real_inner_comm, ((hBX i).2 g).2]
    apply integral_congr_ae
    filter_upwards [hI.coeFn_toLp] with x hx
    dsimp only [i]
    rw [hx, mul_comm]
  · intro g
    rw [((hBY i).2 g).2]
    apply integral_congr_ae
    filter_upwards [hI.coeFn_toLp] with x hx
    dsimp only [i]
    rw [hx]
  · intro f g
    change ⟪f, B_X (Lp.compMeasurePreservingₗ ℝ Y hY g)⟫_ℝ = _
    rw [real_inner_comm, ((hBX _).2 f).2]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving g hY] with x hx
    change Lp.compMeasurePreserving Y hY g x = g (Y x) at hx
    change Lp.compMeasurePreserving Y hY g x * f (X x) = _
    rw [hx, mul_comm]

theorem Entries.action_congr {X Y X' Y' : Ω → Height} {I I' : Ω → ℝ}
    (e : Entries P μ X Y I) (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y')
    (hI : I =ᵐ[P] I') : ∃ e' : Entries P μ X' Y' I', e'.action = e.action := by
  let e' : Entries P μ X' Y' I' :=
    ⟨e.minus, e.plus, e.transition,
      fun g => (e.minus_pair g).trans (integral_congr_ae (by
        filter_upwards [hX, hI] with ω hx hi using congrArg₂ (· * ·) (congrArg g hx) hi)),
      fun g => (e.plus_pair g).trans (integral_congr_ae (by
        filter_upwards [hY, hI] with ω hy hi using congrArg₂ (· * ·) hi (congrArg g hy))),
      fun f g => (e.transition_pair f g).trans (integral_congr_ae (by
        filter_upwards [hX, hY] with ω hx hy using
          congrArg₂ (· * ·) (congrArg f hx) (congrArg g hy)))⟩
  have hs : (∫ ω, I' ω ^ 2 ∂P) = ∫ ω, I ω ^ 2 ∂P :=
    integral_congr_ae (hI.symm.mono fun _ h => congrArg (· ^ 2) h)
  exact ⟨e', funext fun _ => by simp only [Entries.action, e', hs]⟩

theorem Entries.isOrdered {l : ℝ≥0∞} {η : Mollifier} {d v t : ℝ} {ν : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {Θ : Height → ℝ}
    (e : Entries (μ.prod ν) μ Prod.fst
      (fun z => center l (flow η d v ξ 0 t z.1 z.2))
      (fun z => Θ (flow η d v ξ 0 t z.1 z.2) - Θ z.1))
    (hI : MemLp (fun z : Height × Ω => Θ (flow η d v ξ 0 t z.1 z.2) - Θ z.1)
      2 (μ.prod ν)) :
    IsOrderedIncrementMatrix η d v μ ν ξ Θ t e.action :=
  ⟨hI, e.minus, e.plus, e.transition, e.minus_pair, e.plus_pair, e.transition_pair,
    fun _ => rfl⟩

theorem Entries.action_comp {Ω' Ω'' : Type} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P' : Measure Ω'} {P'' : Measure Ω''}
    {X Y : Ω → Height} {X' Y' : Ω' → Height} {X'' Y'' : Ω'' → Height}
    {I : Ω → ℝ} {I' : Ω' → ℝ} {I'' : Ω'' → ℝ}
    (e : Entries P μ X Y I) (e' : Entries P' μ X' Y' I')
    (e'' : Entries P'' μ X'' Y'' I'')
    (hm : e''.minus = e.minus + e.transition e'.minus)
    (hp : ∀ g, ⟪e''.plus, g⟫_ℝ = ⟪e'.plus, g⟫_ℝ + ⟪e.plus, e'.transition g⟫_ℝ)
    (hq : ∀ g, e''.transition g = e.transition (e'.transition g))
    (hs : (∫ ω, I'' ω ^ 2 ∂P'') / 2 =
      (∫ ω, I ω ^ 2 ∂P) / 2 + (∫ ω, I' ω ^ 2 ∂P') / 2 + ⟪e.plus, e'.minus⟫_ℝ) :
    e''.action = e.action ∘ e'.action := by
  funext z
  rcases z with ⟨r, f, u⟩
  apply Prod.ext
  · simp only [Entries.action, Function.comp_apply, hp, hs, inner_add_right, real_inner_smul_right]
    ring
  · apply Prod.ext
    · simp only [Entries.action, Function.comp_apply, hm, hq, map_add, map_smul, smul_add]
      abel
    · rfl

end KPZ.OrderedProof

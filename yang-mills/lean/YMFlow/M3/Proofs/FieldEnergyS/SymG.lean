module

public import YMFlow.M3.Proofs.FieldEnergyS.SymL
public import YMFlow.Lib.Critical.Critical07
public import YMFlow.Lib.Ward.Ward06

/-!
# l.fieldenergy, Part B: the gauge transformations as symmetries

`gSym g`: the rotation of the labels by `Ad_g`. The covariance of `Q`, of `Φ`, of the gauge kernels and of the critical points under
`(V, U) ↦ (gV, g̃U)`, where `g̃` is constant on the cells and `g̃(by) = g(y)`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {b : ℕ} {L : ℕ+}

/-! ## The symmetry -/

/-- The rotation matrix on labels with a position. -/
def rMat {P : Type} (g : P → SU N) : Matrix (P × LieIdx N) (P × LieIdx N) ℝ := fun i j =>
  if i.1 = j.1 then adSUMat (g i.1) i.2 j.2 else 0

theorem rMat_sum {P : Type} [Fintype P] (g : P → SU N) (i : P × LieIdx N) (f : P × LieIdx N → ℝ) :
    ∑ j, rMat g i j * f j = ∑ β, adSUMat (g i.1) i.2 β * f (i.1, β) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · exact Finset.sum_congr rfl fun β _ => by unfold rMat; rw [if_pos rfl]
  · intro p _ hp
    exact Finset.sum_eq_zero fun β _ => by unfold rMat; rw [if_neg fun h => hp h.symm, zero_mul]
  · simp

theorem rMat_orth {P : Type} [Fintype P] [DecidableEq P] (g : P → SU N) : (rMat g).transpose * rMat g = 1 := by
  have h0 : rMat g * (rMat g).transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, rMat_sum g i fun k => (rMat g).transpose k j, Matrix.one_apply]
    have h1 := congrFun (congrFun (YMFlow.Lib.SUChart.adSUMat_mul (g i.1) (g i.1)⁻¹) i.2) j.2
    rw [mul_inv_cancel, YMFlow.Lib.SUChart.adSUMat_one, Matrix.mul_apply, Matrix.one_apply,
      ← YMFlow.Lib.SUChart.adSUMat_transpose] at h1
    by_cases hp : i.1 = j.1
    · refine Eq.trans (Finset.sum_congr rfl fun β _ => ?_) (h1.symm.trans ?_)
      · rw [Matrix.transpose_apply, Matrix.transpose_apply]
        unfold rMat
        rw [if_pos hp.symm, hp]
      · by_cases h : i.2 = j.2
        · rw [if_pos h, if_pos (Prod.ext hp h)]
        · rw [if_neg h, if_neg fun h' => h (congrArg _ h')]
    · rw [if_neg fun h' => hp (congrArg _ h')]
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [Matrix.transpose_apply]
      unfold rMat
      rw [if_neg fun h => hp h.symm, mul_zero]
  exact mul_eq_one_comm.1 h0

theorem rMat_ne {P : Type} {g : P → SU N} {i j : P × LieIdx N} (h : rMat g i j ≠ 0) : i.1 = j.1 := by
  unfold rMat at h
  by_contra h'
  exact h (if_neg h')

/-- `Ad_{g⁻¹}u_α = Σ_β Ad(g)_{αβ}u_β`. -/
theorem ad_inv_basis (g : SU N) (α : LieIdx N) : adSU g⁻¹ (lieBasis N α) = ∑ β, adSUMat g α β • lieBasis N β := by
  rw [← (lieBasis N).sum_repr' (adSU g⁻¹ (lieBasis N α))]
  refine Finset.sum_congr rfl fun β _ => ?_
  have := congrFun (congrFun (YMFlow.Lib.SUChart.adSUMat_transpose g) β) α
  rw [Matrix.transpose_apply] at this
  rw [this]; rfl

/-- **The gauge transformation as a symmetry of the labels.** -/
def gSym (b : ℕ) (g : Gauge (Torus L) N) : LSym b L N where
  O := rMat fun e : Link (Torus L) => g e.1
  Q := rMat g
  σ := ContinuousLinearMap.pi fun e =>
    ((YMFlow.Lib.SUChart.adLIE (g e.1)⁻¹).toContinuousLinearEquiv : Lie N →L[ℝ] Lie N).comp (ContinuousLinearMap.proj e)
  hO := rMat_orth _
  hQ := rMat_orth _
  tree i j h := by rw [rMat_ne h]
  coarse φ ψ h := by rw [rMat_ne h]
  hσ i := by
    have h1 : ∑ j, rMat (fun e : Link (Torus L) => g e.1) i j • atLink j.1 (lieBasis N j.2) =
        atLink i.1 (adSU (g i.1.1)⁻¹ (lieBasis N i.2)) := by
      rw [ad_inv_basis]
      funext e
      rw [Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
      · unfold atLink
        by_cases h : e = i.1
        · subst h
          rw [Pi.single_eq_same]
          exact Finset.sum_congr rfl fun β _ => by
            rw [Pi.smul_apply, Pi.single_eq_same]; unfold rMat; rw [if_pos rfl]
        · rw [Pi.single_eq_of_ne h]
          exact Finset.sum_eq_zero fun β _ => by rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
      · intro p _ hp
        exact Finset.sum_eq_zero fun β _ => by
          unfold rMat; rw [if_neg fun h => hp h.symm, zero_smul]; rfl
      · simp
    rw [h1]
    funext e
    show adSU (g e.1)⁻¹ (atLink i.1 (lieBasis N i.2) e) = _
    unfold atLink
    by_cases h : e = i.1
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.adSU_zero]

theorem gSym_σ (g : Gauge (Torus L) N) (A : Field (Torus L) (Lie N)) (e) : (gSym b g).σ A e = adSU (g e.1)⁻¹ (A e) := rfl

theorem expMul_gauge (b : ℕ) (g : Gauge (Torus L) N) (A : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)) :
    expMul A (gaugeAct g U) = gaugeAct g (expMul ((gSym b g).σ A) U) := by
  funext e
  simp only [expMul, gaugeAct, gSym_σ, YMFlow.Lib.SUChart.expSU_adSU]
  group

/-! ## The gauge kernels -/

/-- The gauge parameter `Z` at `x`. -/
def pS (x : Pt (Torus L)) (Z : Lie N) : Pt (Torus L) → Lie N := fun y => if y = x then Z else 0

theorem single_eq_pS {D : DecidableEq (Pt (Torus L))} (x : Pt (Torus L)) (Z : Lie N) :
    @Pi.single (Pt (Torus L)) (fun _ => Lie N) _ D x Z = pS x Z := by
  funext y
  rw [Pi.single_apply]
  unfold pS
  by_cases h : y = x
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem dker_pS (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)) (i : FLabT L N) (φ : GLabT L N) :
    gaugeDKer U A i φ = inner ℝ (lieBasis N i.2) (gaugeDerivD U A (pS φ.1 (lieBasis N φ.2)) i.1) := by
  unfold gaugeDKer
  rw [single_eq_pS]

theorem ad_pS (g : Gauge (Torus L) N) (φ : GLabT L N) : (fun x => adSU (g x)⁻¹ (pS φ.1 (lieBasis N φ.2) x)) =
    ∑ β, adSUMat (g φ.1) φ.2 β • pS φ.1 (lieBasis N β) := by
  funext x
  rw [Finset.sum_apply]
  by_cases h : x = φ.1
  · have h1 : ∀ Z : Lie N, pS φ.1 Z x = Z := fun Z => if_pos h
    rw [h1]
    refine (congrArg (fun y => adSU (g y)⁻¹ (lieBasis N φ.2)) h).trans ((ad_inv_basis _ _).trans ?_)
    exact Finset.sum_congr rfl fun β _ => (congrArg (adSUMat (g φ.1) φ.2 β • ·) (h1 (lieBasis N β))).symm
  · have h1 : ∀ Z : Lie N, pS φ.1 Z x = 0 := fun Z => if_neg h
    rw [h1, YMFlow.Lib.SUChart.adSU_zero]
    exact (Finset.sum_eq_zero fun β _ => by rw [Pi.smul_apply, h1, smul_zero]).symm

theorem inner_ad_sum (h : SU N) (Y : Lie N) (Z : LieIdx N → Lie N) :
    inner ℝ Y (adSU h (∑ β, Z β)) = ∑ β, inner ℝ Y (adSU h (Z β)) := by
  rw [show adSU h (∑ β, Z β) = YMFlow.Lib.SUChart.adLIE h (∑ β, Z β) from rfl, map_sum, inner_sum]
  rfl

/-- The rotated coefficients of a linear map. -/
theorem lin_rot (g : Gauge (Torus L) N) (T : (Pt (Torus L) → Lie N) →ₗ[ℝ] Lie N) (h : SU N) (Y : Lie N) (φ : GLabT L N) :
    inner ℝ Y (adSU h (T fun x => adSU (g x)⁻¹ (pS φ.1 (lieBasis N φ.2) x))) =
      ∑ ψ : GLabT L N, inner ℝ Y (adSU h (T (pS ψ.1 (lieBasis N ψ.2)))) * rMat g φ ψ := by
  rw [ad_pS, map_sum, inner_ad_sum]
  have h5 := rMat_sum g φ fun ψ => inner ℝ Y (adSU h (T (pS ψ.1 (lieBasis N ψ.2))))
  refine Eq.trans ?_ (h5.symm.trans (Finset.sum_congr rfl fun ψ _ => mul_comm _ _))
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, YMFlow.Lib.SUChart.adSU_smul, inner_smul_right]

theorem dker_rot (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)) (i : FLabT L N)
    (ψ : GLabT L N) : ∑ j, rMat (fun e : Link (Torus L) => g e.1) i j * gaugeDKer U A j ψ =
      inner ℝ (lieBasis N i.2) (adSU (g i.1.1) (gaugeDerivD U A (pS ψ.1 (lieBasis N ψ.2)) i.1)) := by
  refine (rMat_sum (fun e : Link (Torus L) => g e.1) i fun j => gaugeDKer U A j ψ).trans ?_
  rw [YMFlow.Lib.Taylor.inner_adSU_expand]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [dker_pS]
  rfl

theorem tendsto_gSym (b : ℕ) (g : Gauge (Torus L) N) (e : Link (Torus L)) :
    Tendsto (fun A : Field (Torus L) (Lie N) => (gSym b g).σ A e) (𝓝 0) (𝓝 0) := by
  have h1 : Continuous fun A : Field (Torus L) (Lie N) => (gSym b g).σ A e :=
    (continuous_apply e).comp (gSym b g).σ.continuous
  have h2 := h1.tendsto 0
  have h3 : (gSym b g).σ 0 e = 0 := by rw [map_zero]; rfl
  rwa [h3] at h2

theorem dker_gauge (b : ℕ) (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) :
    ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)), ∀ i φ, gaugeDKer (gaugeAct g U) A i φ =
      ∑ ψ, (∑ j, (gSym b g).O i j * gaugeDKer U ((gSym b g).σ A) j ψ) * (gSym b g).Q φ ψ := by
  have h1 : ∀ᶠ A in 𝓝 (0 : Field (Torus L) (Lie N)), ∀ e, ∃ T : (Pt (Torus L) → Lie N) →ₗ[ℝ] Lie N,
      ∀ φ, gaugeDerivD U ((gSym b g).σ A) φ e = T φ := eventually_all.2 fun e => by
    filter_upwards [(tendsto_gSym b g e).eventually (gaugeDerivD_lin (N := N) (R := Torus L))] with A hA
    exact hA U _ e rfl
  filter_upwards [h1] with A hA i φ
  obtain ⟨T, hT⟩ := hA i.1
  rw [dker_pS, gaugeDerivD_gauge]
  refine (congrArg (fun Z => inner ℝ (lieBasis N i.2) (adSU (g i.1.1) Z)) (hT _)).trans ?_
  refine (lin_rot g T (g i.1.1) _ φ).trans (Finset.sum_congr rfl fun ψ _ => congrArg (· * _) ?_)
  refine Eq.trans ?_ (dker_rot g U ((gSym b g).σ A) i ψ).symm
  rw [hT]

theorem gcov_gauge {TT : Type} {tg : GaugeTarget (Torus L) N TT} {G : GaugeKernels (Torus L) N TT} {δ c : ℝ} {C : ℕ → ℝ}
    (g : Gauge (Torus L) N) {U : Field (Torus L) (SU N)} (hG : IsGaugeCondOn (InCoarseT b (L := L)) tg δ c C G)
    (hU : ∀ p, absSU (hol U p) ≤ δ) : GCov (gSym b g) tg G U (gaugeAct g U) where
  D := dker_gauge b g U
  k := by
    refine ⟨tg.rep g, fun τ hτ i => ?_⟩
    rw [(hG U hU).2.2.1 g τ i hτ]
    refine tsum_congr fun τ' => ?_
    split_ifs
    · refine Eq.trans ?_ (congrArg (tg.rep g τ τ' * ·)
        (rMat_sum (fun e : Link (Torus L) => g e.1) i fun j => G.k U τ' j).symm)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have := congrFun (congrFun (YMFlow.Lib.SUChart.adSUMat_transpose (g i.1.1)) β) i.2
      rw [Matrix.transpose_apply] at this
      rw [← this]; ring
    · rfl

end YMFlow.M3.Proofs.FieldEnergyS

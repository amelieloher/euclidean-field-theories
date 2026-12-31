module

public import YMFlow.M2.Proofs.Output.SymT
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical07
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.SUChart.RJ1
import YMFlow.Lib.Torus.Torus03

/-!
# Point symmetries of the Laplace integral on a torus (Steps 1-2 of l.output, 08:252-280)

For a point symmetry `σ` the change of variables `U ↦ U^σ` on the fine torus preserves Haar measure and maps
the integrand at `V^σ` to the integrand at `V` (`LocalAction.symm` through `onTorus_pull`, part (ii) of
Axiom a.average through `Q_sym`, and `ρ(V⁻¹) = ρ(V)`). So `I_r(V^σ)` is the integral at `V` over
`{U : U^σ ∈ 𝒱_r}`, a region of l.laplace (ii) between `𝒱_{r/M}` and `𝒱_{Mr}`, `M = 8b + 1` (the paper's set
`Ṽ_ε(V)` is replaced by this region). l.laplace (ii) and the uniqueness of the expansion give
`P^Λ_j(B^σ) = P^Λ_j(B)` (`torusPj_sym`), with the signed pull `B^σ` of Lie algebra fields (`pullL`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open MeasureTheory Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

section Gen

variable {R : Type} [CommRing R]

theorem pullR_fun {G : Type} [Group G] (σ : PointSym) (U : Link R → G) :
    (σ.toSym : Sym R).pull U = fun e => if orR σ e then U (lkR σ e) else (U (lkR σ e))⁻¹ := rfl

theorem orR_mul (τ σ : PointSym) (e : Link R) :
    orR (Lib.LatticeSym.mulPS τ σ) e = (orR σ e == orR τ (lkR σ e)) := by
  obtain ⟨x, i⟩ := e
  by_cases h1 : σ.2 (σ.1 i) = true <;> by_cases h2 : τ.2 (τ.1 (σ.1 i)) = true <;>
    simp [orR_def, lkR_def, Lib.LatticeSym.mulPS_perm, Lib.LatticeSym.mulPS_flip, h1, h2]

theorem pullR_mul {G : Type} [Group G] (τ σ : PointSym) (U : Link R → G) :
    ((Lib.LatticeSym.mulPS τ σ).toSym : Sym R).pull U = (σ.toSym : Sym R).pull ((τ.toSym : Sym R).pull U) := by
  funext e
  simp only [pullR_fun, lkR_mul, orR_mul]
  cases orR σ e <;> cases orR τ (lkR σ e) <;> simp

theorem pullR_id {G : Type} [Group G] (U : Link R → G) : (Lib.LatticeSym.idPS.toSym : Sym R).pull U = U := by
  funext e
  obtain ⟨x, i⟩ := e
  simp [pullR_fun, lkR_id, orR_def, Lib.LatticeSym.idPS_flip]

theorem pullR_inv_pull {G : Type} [Group G] (σ : PointSym) (U : Link R → G) :
    ((inversePointSym σ).toSym : Sym R).pull ((σ.toSym : Sym R).pull U) = U := by
  rw [← pullR_mul, Lib.LatticeSym.inv_mulPS, pullR_id]

end Gen

theorem rho_sgn (b : Bool) (a q : SU N) :
    rho ((if b then a else a⁻¹) * (if b then q else q⁻¹)⁻¹) = rho (a * q⁻¹) := by
  cases b
  · simp only [Bool.false_eq_true, if_false, inv_inv]
    rw [← Lib.Misc.rho_inv, mul_inv_rev, inv_inv, ← Lib.SUChart.rho_conj (q⁻¹ * a) q]
    congr 1
    group
  · rfl

/-- `Q_e` of the pulled field, near the flat field (part (ii) of Axiom a.average). -/
theorem qLocal_pull (K : Construction N ε) (Lc : ℕ+) (σ : PointSym)
    (U : Field (Torus (K.fineSide Lc)) (SU N)) (hU : ∀ p, absSU (hol U p) ≤ K.δ₀)
    (hU' : ∀ p, absSU (hol ((σ.toSym : Sym (Torus (K.fineSide Lc))).pull U) p) ≤ K.δ₀)
    (e : Link (Torus Lc)) :
    K.qLocal ((σ.toSym : Sym (Torus (K.fineSide Lc))).pull U) e =
      (σ.toSym : Sym (Torus Lc)).pull (fun f => K.qLocal U f) e := by
  have h : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc := rfl
  have hlaw := K.Q_sym h (σ.toSym : Sym (Torus Lc)) U
  rw [lift_toSym] at hlaw
  have hFm : Measurable fun ω => K.Q h ((σ.toSym : Sym (Torus (K.fineSide Lc))).pull U) ω :=
    (K.Q_meas h).comp (measurable_const.prodMk measurable_id)
  refine Lib.Torus.dirac _ _ hFm hlaw e _ _ (fun ω => K.Q_flat h _ ω e fun p _ => hU' p) (fun ω => ?_)
  simp only [pullR_fun]
  rw [K.Q_flat h U ω _ fun p _ => hU p]
  rfl

/-- **The integrand is invariant.** -/
theorem integrandI_pull (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (β : ℝ)
    {Lc : ℕ+} (σ : PointSym) (V : Field (Torus Lc) (SU N)) (U : Field (Torus (K.fineSide Lc)) (SU N))
    (hU : ∀ p, absSU (hol U p) ≤ K.δ₀)
    (hU' : ∀ p, absSU (hol ((σ.toSym : Sym (Torus (K.fineSide Lc))).pull U) p) ≤ K.δ₀) :
    Lib.Critical.integrandI K W β ((σ.toSym : Sym (Torus Lc)).pull V) ((σ.toSym : Sym (Torus (K.fineSide Lc))).pull U) =
      Lib.Critical.integrandI K W β V U := by
  have hs : ∀ h : Fin (q + 1), (W h).onTorus ((σ.toSym : Sym (Torus (K.fineSide Lc))).pull U) =
      (W h).onTorus U := fun h => onTorus_pull _ σ U
  have hq : ∑ f, rho ((σ.toSym : Sym (Torus Lc)).pull V f *
      (K.qLocal ((σ.toSym : Sym (Torus (K.fineSide Lc))).pull U) f)⁻¹) = ∑ f, rho (V f * (K.qLocal U f)⁻¹) := by
    simp only [qLocal_pull K Lc σ U hU hU']
    simp only [pullR_fun]
    simp only [rho_sgn]
    exact Fintype.sum_equiv (lkEquiv σ) _ _ fun f => rfl
  unfold Lib.Critical.integrandI torusPhi
  simp only [hs, hq]

/-! ## The region -/

/-- The region `{U : U^σ ∈ 𝒱_r}`. -/
def regionS (K : Construction N ε) {Lc : ℕ+} (σ : PointSym) (r : ℝ) :
    Set (Field (Torus (K.fineSide Lc)) (SU N)) :=
  {U | (σ.toSym : Sym (Torus (K.fineSide Lc))).pull U ∈ regionV K Lc r}

theorem isCoarseOne_ap (K : Construction N ε) {Lc : ℕ+} (σ : PointSym) (g : Gauge (Torus (K.fineSide Lc)) N)
    (hg : IsCoarseOneGauge K g) : IsCoarseOneGauge K (fun x => g (Lib.LatticeSym.ap σ x)) := by
  intro y
  simp only
  rw [ap_coarsePt]
  exact hg _

theorem treeFix_pull (K : Construction N ε) {Lc : ℕ+} (σ : PointSym) (U : Field (Torus (K.fineSide Lc)) (SU N)) :
    treeFix K ((σ.toSym : Sym (Torus (K.fineSide Lc))).pull (treeFix K U)) =
      treeFix K ((σ.toSym : Sym (Torus (K.fineSide Lc))).pull U) := by
  have e : treeFix K U = gaugeAct (treeGaugeT K U) U := rfl
  rw [e, pullR_gaugeAct]
  exact treeFix_coarseOne K _ (isCoarseOne_ap K σ _ fun y => Lib.Critical.treeGaugeT_coarse K U y) _

theorem pull_mem_regionV (K : Construction N ε) {Lc : ℕ+} (σ : PointSym) {r : ℝ} (hr : 0 ≤ r)
    {U : Field (Torus (K.fineSide Lc)) (SU N)} (hU : U ∈ regionV K Lc r) :
    (σ.toSym : Sym (Torus (K.fineSide Lc))).pull U ∈ regionV K Lc ((8 * K.b + 1) * r) := by
  intro e
  rw [← treeFix_pull]
  exact absSU_treeFix_le K _ hr ((pull_small_iff σ _ r).2 hU) e

theorem measurableSet_regionS (K : Construction N ε) (Lc : ℕ+) (σ : PointSym) (r : ℝ) :
    MeasurableSet (regionS K (Lc := Lc) σ r) := by
  have : regionS K (Lc := Lc) σ r = pullE σ (K.fineSide Lc) ⁻¹' regionV K Lc r := by
    ext U
    simp only [regionS, Set.mem_setOf_eq, Set.mem_preimage, pullE_apply]
  rw [this]
  exact (pullE σ (K.fineSide Lc)).measurable (Lib.Critical.measurableSet_regionV K Lc r)

theorem isLaplaceRegion_regionS (K : Construction N ε) (Lc : ℕ+) (σ : PointSym) {r : ℝ} (hr : 0 < r)
    (hr' : (8 * K.b + 1) * r ≤ K.δ₀ / 4) :
    IsLaplaceRegion K ((8 * K.b + 1) * r) (r / (8 * K.b + 1)) (regionS K (Lc := Lc) σ r) := by
  have hM : (1 : ℝ) ≤ 8 * K.b + 1 := by have : (0 : ℝ) ≤ K.b := Nat.cast_nonneg _; linarith
  have hM0 : (0 : ℝ) < 8 * K.b + 1 := by linarith
  refine ⟨by positivity, ?_, hr', measurableSet_regionS K Lc σ r, ?_, ?_, ?_⟩
  · calc r / (8 * K.b + 1) ≤ r := div_le_self hr.le hM
      _ ≤ (8 * K.b + 1) * r := le_mul_of_one_le_left hr.le hM
  · intro U hU
    have := pull_mem_regionV K σ (by positivity) hU
    rwa [mul_div_cancel₀ _ hM0.ne'] at this
  · intro U hU
    have hU' : (σ.toSym : Sym (Torus (K.fineSide Lc))).pull U ∈ regionV K Lc r := hU
    have := pull_mem_regionV K (inversePointSym σ) hr.le hU'
    rwa [pullR_inv_pull] at this
  · intro g hg U
    simp only [regionS, Set.mem_setOf_eq, pullR_gaugeAct]
    rw [mem_regionV_gauge K _ (isCoarseOne_ap K σ g hg)]

/-- **`I_r(V^σ)` is the integral at `V` over `regionS`.** -/
theorem Ieps_pull (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (β : ℝ)
    {Lc : ℕ+} (σ : PointSym) {r : ℝ} (hr : 0 ≤ r) (hδ : 4 * ((8 * K.b + 1) * r) ≤ K.δ₀)
    (V : Field (Torus Lc) (SU N)) :
    Ieps K W β r ((σ.toSym : Sym (Torus Lc)).pull V) = laplaceOn K W β (regionS K σ r) V := by
  have hM : (1 : ℝ) ≤ 8 * K.b + 1 := by have : (0 : ℝ) ≤ K.b := Nat.cast_nonneg _; linarith
  rw [Lib.Critical.Ieps_eq_integrandI]
  have hmp := measurePreserving_pullE (N := N) σ (K.fineSide Lc)
  rw [← hmp.setIntegral_preimage_emb (pullE σ (K.fineSide Lc)).measurableEmbedding]
  have e : pullE σ (K.fineSide Lc) ⁻¹' regionV K Lc r = regionS K σ r := by
    ext U
    simp only [regionS, Set.mem_setOf_eq, Set.mem_preimage, pullE_apply]
  rw [e]
  refine setIntegral_congr_fun (measurableSet_regionS K Lc σ r) fun U hU => ?_
  simp only [pullE_apply]
  have hU' : (σ.toSym : Sym (Torus (K.fineSide Lc))).pull U ∈ regionV K Lc r := hU
  have hU1 : U ∈ regionV K Lc ((8 * K.b + 1) * r) := by
    have := pull_mem_regionV K (inversePointSym σ) hr hU'
    rwa [pullR_inv_pull] at this
  have h4 : 4 * r ≤ K.δ₀ := le_trans (by nlinarith) hδ
  exact integrandI_pull K W β σ V U (hol_small_of_regionV K hδ hU1) (hol_small_of_regionV K h4 hU')

end YMFlow.M2.Proofs.Output

module

public import Phi44.Proofs.S12.OneLink.Transport
public import Phi44.Statements.S12.ConditionalLinkBounds
import Mathlib.Tactic.Linarith

/-!
# The energy of one step of the tuned flow (Lemma 12.1, paper lines 3858–3903)

For the tuned flow `T`, the mass `λ_M` and the level `j < M`, the facts that the proof of Lemma 12.1 reads about `H_j` (on the side `b ·
levelSide (j+1)` of one step) are collected here from the window of the tuned mass (`TunedMass.Stmt`), the expansion of the energy
(`EnergyExpansion.Stmt`) and the bounds at every field (`BoundsAtEveryField.Stmt`):
`H_j` is a mixture of size `K√g_j` (shifted energy with `z = 0`, `f = 0`), smooth and even, `|H_j'' - C_j⁻¹| ≤ C(1 + K'g_j) g_j ⟦1⟧_{ϱ'}(·; φ)`,
`|∂³H_j| ≤ C_b K² g_j ⟦1⟧_{ϱ'}(·; φ)`, and the reference covariance `C_j` is positive definite. The coordinates `(ν_j, g_j)` of the family
of `T` are those of the window, by uniqueness of the coordinates at the mass.
-/

open scoped ContDiff Matrix

namespace Phi44.Proofs

/-- The mass `t_j = θ b^{2(j - M)}` is positive and at most `θ/b²` if `j < M`. -/
public theorem oneLink_sched_bounds {b : ℕ} (hb : 3 ≤ b) {θ : ℝ} (hθ : 0 < θ) {M j : ℕ} (hj : j < M) :
    0 < schedAt b M θ j ∧ schedAt b M θ j ≤ θ / (b : ℝ) ^ 2 := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  unfold schedAt
  refine ⟨mul_pos hθ (zpow_pos hb0 _), ?_⟩
  have h : (b : ℝ) ^ (2 * ((j : ℤ) - M)) ≤ (b : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ hb1 (by omega)
  calc θ * (b : ℝ) ^ (2 * ((j : ℤ) - M)) ≤ θ * (b : ℝ) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left h hθ.le
    _ = θ / (b : ℝ) ^ 2 := by rw [zpow_neg, zpow_ofNat]; ring

/-- **The facts about the energy of one step of the tuned flow.** -/
public theorem oneLink_level (D : TunedSetup) (g : ℝ) (T : TunedFlow D g) (cst : AdmConstants) (hθc : cst.θ = D.θ)
    (hb3 : 3 ≤ D.b) (hodd : Odd D.b) (hθ0 : 0 < D.θ) (hQ : Even D.Q) (hg0 : 0 < g) (hg1 : g ≤ 1 / 2)
    {K CK C5 CE Cb ε₀ : ℝ} (hK : 0 ≤ K) (hC5 : 0 ≤ C5)
    (hTM : ∀ (M : ℕ) (s : Stop D.b D.θ M) (mass : ℝ),
      IsStopMass D.b D.Q M D.θ g s.n s.θ' D.Cbar D.K' mass →
      ∃ α β : ℝ, α < mass ∧ mass < β ∧ UniqueFlowCoords D.b D.Q M D.θ g s.sched s.n (Set.Ioo α β) ∧
        ∀ ν r gm : ℕ → ℝ → ℝ, IsFlowCoords D.b D.Q M D.θ g s.sched s.n (Set.Ioo α β) ν r gm →
          ∀ m ≤ s.n,
            InWindow D.b m (levelSide D.Q D.b M m) cst (s.sched m) K CK g 0 (flowEnergy D.b D.Q M mass g m)
              (ν m mass) (r m mass) (gm m mass) ∧
            AdmBase cst D.b m (levelSide D.Q D.b M m) (K * Real.sqrt (gm m mass))
              (flowEnergy D.b D.Q M mass g m) (ν m mass) (s.sched m) ∧
            ∀ x y, |hessian (flowEnergy D.b D.Q M mass g m) 0 x y -
              (refCov D.b m (levelSide D.Q D.b M m) (ν m mass) (s.sched m))⁻¹ x y| ≤
                C5 * gm m mass * env cst.ϱ' 1 ![x, y])
    (hE : ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ) (H : TorusField N → ℝ) (ν r g' : ℝ),
      IsCoords D.b m N D.θ t H ν r g' → 0 < g' → g' ≤ 1 → RemainderLE D.b m N cst.ϱ' D.θ t H ν r g' (CK * g' ^ 2) →
      |r| ≤ CK * g' ^ 2 →
      (refCov D.b m N ν t).PosDef ∧
      ∀ (φ : TorusField N) (x y : TorusSite N),
        |hessian H φ x y - (refCov D.b m N ν t)⁻¹ x y| ≤
          CE * (1 + CK * g') * g' * envGrowth cst.ϱ' (fun _ => 1) ![x, y] φ)
    (hS : ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (ε : ℝ) (H : TorusField N → ℝ),
      IsAdmissible cst D.b m N ε H → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) cst.θ, ∀ a : ℝ, 0 ≤ a →
      (∀ x y, |hessian H 0 x y - (refCov D.b m N ν t)⁻¹ x y| ≤ a * env cst.ϱ' 1 ![x, y]) →
      ∀ φ : TorusField N, ∀ xs : Fin 3 → TorusSite N,
        |derivEntry 3 H φ xs| ≤ Cb * ε ^ 2 * envGrowth cst.ϱ' (fun _ => 1) xs φ)
    (M : ℕ) (hM : 1 ≤ M) (hε : K * Real.sqrt (2 * g) ≤ ε₀) (j : ℕ) (hj : j < M) :
    0 < T.coup M j ∧ T.coup M j ≤ 2 * g ∧ |T.nu M j - 1| ≤ 1 / 4 ∧
    0 < schedAt D.b M D.θ j ∧ schedAt D.b M D.θ j ≤ D.θ / (D.b : ℝ) ^ 2 ∧
    IsMixture cst D.b j (D.b * levelSide D.Q D.b M (j + 1)) ε₀ (stepEnergy D.b D.Q M (T.lam M) g j) ∧
    ContDiff ℝ ∞ (stepEnergy D.b D.Q M (T.lam M) g j) ∧
    fderiv ℝ (stepEnergy D.b D.Q M (T.lam M) g j) 0 = 0 ∧
    (refCov D.b j (D.b * levelSide D.Q D.b M (j + 1)) (T.nu M j) (schedAt D.b M D.θ j)).PosDef ∧
    (∀ (φ : TorusField (D.b * levelSide D.Q D.b M (j + 1))) (x y : TorusSite (D.b * levelSide D.Q D.b M (j + 1))),
      |hessian (stepEnergy D.b D.Q M (T.lam M) g j) φ x y -
        (refCov D.b j (D.b * levelSide D.Q D.b M (j + 1)) (T.nu M j) (schedAt D.b M D.θ j))⁻¹ x y| ≤
          (CE * (1 + CK * T.coup M j) * T.coup M j) * envGrowth cst.ϱ' (fun _ => 1) ![x, y] φ) ∧
    (∀ (φ : TorusField (D.b * levelSide D.Q D.b M (j + 1))) (xs : Fin 3 → TorusSite (D.b * levelSide D.Q D.b M (j + 1))),
      |derivEntry 3 (stepEnergy D.b D.Q M (T.lam M) g j) φ xs| ≤
        (Cb * K ^ 2 * T.coup M j) * envGrowth cst.ϱ' (fun _ => 1) xs φ) := by
  set s := Stop.last D.b D.θ M hM hb3 hodd hθ0 with hs
  have hmass : IsStopMass D.b D.Q M D.θ g s.n s.θ' D.Cbar D.K' (T.lam M) := T.isTunedMass M hM
  obtain ⟨α, β, hα, hβ, hU, hAll⟩ := hTM M s (T.lam M) hmass
  obtain ⟨ν', r', gm', hFC⟩ := hU.exists_isFlowCoords
  obtain ⟨rT, hT⟩ := T.isFlowCoords M hM
  have hjn : j ≤ s.n := hj.le
  have hmem : T.lam M ∈ Set.Ioo α β := ⟨hα, hβ⟩
  have hUs : UniqueFlowCoords D.b D.Q M D.θ g s.sched s.n {T.lam M} := fun m hm l hl => by
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact hU m hm _ hmem
  have hFC' : IsFlowCoords D.b D.Q M D.θ g s.sched s.n {T.lam M} ν' r' gm' := fun m hm l hl => by
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact hFC m hm _ hmem
  have hEq := IsFlowCoords.eq_of_unique D.b D.Q M hUs hT hFC' hjn (Set.mem_singleton _)
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨hnu, -, hgm⟩ := hEq
  obtain ⟨⟨-, hadm, hco, hrem, hg0', hg2, hν, hr'⟩, hbase, hhess⟩ := hAll ν' r' gm' hFC j hjn
  rw [← hnu] at hν hbase hhess hco hrem
  rw [← hgm] at hg0' hg2 hrem hbase hhess hco hadm hr'
  have hsch : s.sched j = schedAt D.b M D.θ j := rfl
  rw [hsch] at hbase hhess hco hrem
  obtain ⟨hts0, hts⟩ := oneLink_sched_bounds hb3 hθ0 hj
  rw [hθc] at hco hrem
  have hN : Even (levelSide D.Q D.b M j) := hQ.mul_right _
  have hr0 : |r' j (T.lam M)| ≤ CK * T.coup M j ^ 2 := by simpa using hr'
  have hg1' : T.coup M j ≤ 1 := by linarith
  obtain ⟨hpd, hhessAll⟩ := hE _ hN j (schedAt D.b M D.θ j) (flowEnergy D.b D.Q M (T.lam M) g j) (T.nu M j)
    (r' j (T.lam M)) (T.coup M j) hco hg0' hg1' hrem hr0
  have hside := levelSide_succ D.Q D.b M j hj
  have hV : stepEnergy D.b D.Q M (T.lam M) g j = transportEnergy hside (flowEnergy D.b D.Q M (T.lam M) g j) :=
    stepEnergy_eq D.b D.Q M (T.lam M) g j hj
  have hν2 : T.nu M j ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    have := abs_le.mp hν
    constructor <;> linarith [this.1, this.2]
  have hts' : schedAt D.b M D.θ j ≤ cst.θ := by
    rw [hθc]
    refine hts.trans ?_
    have : (1 : ℝ) ≤ (D.b : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ D.b))
    exact div_le_self hθ0.le this
  -- admissibility on the side of the step
  have hadm' : IsAdmissible cst D.b j (D.b * levelSide D.Q D.b M (j + 1)) (K * Real.sqrt (T.coup M j))
      (stepEnergy D.b D.Q M (T.lam M) g j) := by
    have := (transportEnergy_iff hside (fun k H => ∀ [NeZero k],
      IsAdmissible cst D.b j k (K * Real.sqrt (T.coup M j)) H) (flowEnergy D.b D.Q M (T.lam M) g j)).1 hadm
    rw [hV]
    exact this
  have hbase' : AdmBase cst D.b j (D.b * levelSide D.Q D.b M (j + 1)) (K * Real.sqrt (T.coup M j))
      (stepEnergy D.b D.Q M (T.lam M) g j) (T.nu M j) (schedAt D.b M D.θ j) := by
    have := (transportEnergy_iff hside (fun k H => ∀ [NeZero k],
      AdmBase cst D.b j k (K * Real.sqrt (T.coup M j)) H (T.nu M j) (schedAt D.b M D.θ j))
      (flowEnergy D.b D.Q M (T.lam M) g j)).1 hbase
    rw [hV]
    exact this
  have hεle : K * Real.sqrt (T.coup M j) ≤ ε₀ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg2) hK).trans hε
  have hcont : ContDiff ℝ ∞ (stepEnergy D.b D.Q M (T.lam M) g j) := hadm'.2.1.1
  have heven : ∀ φ, stepEnergy D.b D.Q M (T.lam M) g j (-φ) = stepEnergy D.b D.Q M (T.lam M) g j φ :=
    hadm'.2.1.2.1
  refine ⟨hg0', hg2, hν, hts0, hts, ?_, hcont, oneLink_fderiv_even (hcont.differentiable (by simp)) heven, ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    apply subset_convexHull ℝ
    have hstep : IsStepAdmissible cst D.b j (D.b * levelSide D.Q D.b M (j + 1)) (K * Real.sqrt (T.coup M j))
        (stepEnergy D.b D.Q M (T.lam M) g j) := ⟨hadm', T.nu M j, schedAt D.b M D.θ j, by rw [hθc]; exact hts, hbase'⟩
    have := IsMixtureComponent.shifted (K := cst) (b := D.b) (m := j) (N := D.b * levelSide D.Q D.b M (j + 1))
      (ε₀ := ε₀) (stepEnergy D.b D.Q M (T.lam M) g j) (K * Real.sqrt (T.coup M j)) 0 0 hεle hstep
    have e : (fun φ => stepEnergy D.b D.Q M (T.lam M) g j φ + 0) =
        fun φ => stepEnergy D.b D.Q M (T.lam M) g j (φ + 0) - (0 : TorusField (D.b * levelSide D.Q D.b M (j + 1))) ⬝ᵥ φ := by
      funext φ
      simp
    rw [Set.mem_ofPred_eq, e]
    exact this
  · have := (transportEnergy_iff hside (fun k H => ∀ [NeZero k], (refCov D.b j k (T.nu M j)
      (schedAt D.b M D.θ j)).PosDef) (flowEnergy D.b D.Q M (T.lam M) g j)).1 hpd
    exact this
  · have := (transportEnergy_iff hside (fun k H => ∀ [NeZero k], ∀ (φ : TorusField k) (x y : TorusSite k),
      |hessian H φ x y - (refCov D.b j k (T.nu M j) (schedAt D.b M D.θ j))⁻¹ x y| ≤
        (CE * (1 + CK * T.coup M j) * T.coup M j) * envGrowth cst.ϱ' (fun _ => 1) ![x, y] φ)
      (flowEnergy D.b D.Q M (T.lam M) g j)).1 hhessAll
    rw [hV]
    exact this
  · have hbd := hS _ hN j (K * Real.sqrt (T.coup M j)) (flowEnergy D.b D.Q M (T.lam M) g j) hadm (T.nu M j) hν2
      (schedAt D.b M D.θ j) ⟨hts0, hts'⟩ (C5 * T.coup M j) (mul_nonneg hC5 hg0'.le) hhess
    have hsq : (K * Real.sqrt (T.coup M j)) ^ 2 = K ^ 2 * T.coup M j := by
      rw [mul_pow, Real.sq_sqrt hg0'.le]
    have := (transportEnergy_iff hside (fun k H => ∀ [NeZero k], ∀ (φ : TorusField k) (xs : Fin 3 → TorusSite k),
      |derivEntry 3 H φ xs| ≤ (Cb * K ^ 2 * T.coup M j) * envGrowth cst.ϱ' (fun _ => 1) xs φ)
      (flowEnergy D.b D.Q M (T.lam M) g j)).1 (fun φ xs => by
        have := hbd φ xs
        rw [hsq] at this
        linarith)
    rw [hV]
    exact this

end Phi44.Proofs

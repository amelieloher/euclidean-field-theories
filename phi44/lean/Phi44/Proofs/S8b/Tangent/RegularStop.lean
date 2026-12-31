module

public import Phi44.Proofs.S8b.Tangent.Continuation
public import Phi44.Proofs.S8b.Tangent.Germ
public import Phi44.Proofs.S8b.Tangent.DerivativeBound
import Phi44.Proofs.S8b.Shoot.StopGeometry
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Regularity of the tuning map and its derivative at a single stop. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology ContDiff

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- At every allowed stop the local fitted charts are valid on the
physical schedule, including at the boundary of the last-mass interval. -/
public theorem tangent_regular_stop (hAvg : FlowGaussianAverages.Stmt)
    (hRef : ReferenceTotals.partRef.Stmt) {θ g Cbar K' l : ℝ}
    (hQ : IsDepthRatio b θ Q) (hθ : θ ≤ 1) (hg : 0 < g) (s : Stop b θ M)
    {Λ : ℝ → ℝ} (hl : Λ s.θ' = l)
    (hΛ : ∀ u ∈ Icc (θ / (b : ℝ) ^ 2) θ, IsStopMass b Q M θ g s.n u Cbar K' (Λ u))
    (hunique : ∀ u ∈ Icc (θ / (b : ℝ) ^ 2) θ,
      ∃! q, IsStopMass b Q M θ g s.n u Cbar K' q)
    (hband : |l - bandCentre (s.sched 0)| < Cbar * g)
    {S : Set ℝ} (hS : S ∈ 𝓝 l) (hu : UniqueFlowCoords b Q M θ g s.sched s.n S)
    {ν r G : ℕ → ℝ → ℝ} (hco : IsFlowCoords b Q M θ g s.sched s.n S ν r G)
    (hν : ∀ m ≤ s.n, ν m l ∈ Ioo (1 / 2 : ℝ) 2)
    (hwalls : ∀ m ≤ s.n, |r m l| < K' * couplingScale g m ^ 2)
    {d : ℕ → ℝ} (hd : ∀ m ≤ s.n, 1 / 2 ≤ d m)
    (hvertical : ∀ m ≤ s.n,
      HasDerivAt (coordPsi b m (levelSide Q b M m) (s.sched m) (flowEnergy b Q M l g m))
        (d m) (ν m l))
    (hνbare : DifferentiableAt ℝ (ν s.n) l)
    {X : ℝ} (hX : X ≠ 0) (hXder : HasDerivAt (r s.n) X l)
    {E : ℝ}
    (hTerminal : ∀ V : ℝ → ℝ, V s.θ' = ν s.n l →
      (∀ P : ℝ, HasDerivAt (fun u => coordPsi b s.n (levelSide Q b M s.n) u
        (flowEnergy b Q M l g s.n) (ν s.n l)) P s.θ' →
        HasDerivAt V (-P / d s.n) s.θ') →
      ∃ D, HasDerivAt (fun u => matrixTotal
        (refAvgHessian b s.n (levelSide Q b M s.n) (V u) u (flowEnergy b Q M l g s.n)) -
        u * tangentD b s.n u) D s.θ' ∧
        |D + tangentD b s.n s.θ' ^ 2| ≤ E * G s.n l) :
    let I := Icc (θ / (b : ℝ) ^ 2) θ
    ContDiffWithinAt ℝ 1 Λ I s.θ' ∧
      |derivWithin Λ I s.θ' * (((b : ℝ) ^ s.n) ^ 2 * zCoord b s.n (ν s.n) (r s.n) l) - 1| ≤
        9 * E * G s.n l := by
  intro I
  classical
  have hlS := mem_of_mem_nhds hS
  have hsI : s.θ' ∈ I := ⟨s.lower,s.upper⟩
  have hmass : IsStopMass b Q M θ g s.n s.θ' Cbar K' l := hl ▸ hΛ s.θ' hsI
  have hr₀ := tangent_stop_zero s hmass hlS hu hco
  have hcharts (m : ℕ) (hm : m ≤ s.n) :
      ∃ V R G' : ℝ × ℝ → ℝ,
        V (l,s.θ') = ν m l ∧ R (l,s.θ') = r m l ∧ G' (l,s.θ') = G m l ∧
        ContDiffAt ℝ 1 V (l,s.θ') ∧ ContDiffAt ℝ 1 R (l,s.θ') ∧
        (∀ᶠ p in 𝓝 (l,s.θ'), p.2 ∈ I → IsCoords b m (levelSide Q b M m) θ
          (schedAt b s.n p.2 m) (flowEnergy b Q M p.1 g m) (V p) (R p) (G' p)) ∧
        (m = s.n → ∀ᶠ u in 𝓝 s.θ',
          V (l,u) * R (l,u) * tangentD b m u ^ 2 =
            matrixTotal (refAvgHessian b m (levelSide Q b M m) (V (l,u)) u (flowEnergy b Q M l g m)) -
            u * tangentD b m u) ∧
        (m = s.n → ∀ P : ℝ, HasDerivAt (fun u => coordPsi b m (levelSide Q b M m) u
          (flowEnergy b Q M l g m) (ν m l)) P s.θ' →
          HasDerivAt (fun u => V (l,u)) (-P / d m) s.θ') := by
    have hbas : ∀ᶠ u in 𝓝 l, ContDiff ℝ 8 (flowEnergy b Q M u g m) ∧
        (∀ φ, flowEnergy b Q M u g m (-φ) = flowEnergy b Q M u g m φ) ∧
        IsLatticeSymmetric (flowEnergy b Q M u g m) :=
      (show ∀ᶠ u in 𝓝 l, u ∈ S from hS).mono fun u h => ⟨(hco m hm u h).1.2.2.1, (hco m hm u h).1.2.2.2.1,
        (hco m hm u h).1.2.2.2.2.1⟩
    obtain ⟨V, R, G', hV₀, hR₀, hG₀, hV, hR, _, hchart, hnorm, hder⟩ :=
      tangent_coordinate_chart hAvg hRef s.three_le_b s.odd_b hQ.2.2.1 hg (hm.trans s.n_le) hθ
        (hν m hm) (hco m hm l hlS) hbas
        (ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hd m hm))) (hvertical m hm)
    let L (p : ℝ × ℝ) := (p.1, schedAt b s.n p.2 m)
    have hL : ContDiffAt ℝ 1 L (l,s.θ') := by unfold L schedAt; fun_prop
    have hLt : Tendsto L (𝓝 (l,s.θ')) (𝓝 (l,s.sched m)) := hL.continuousAt.tendsto
    refine ⟨V ∘ L, R ∘ L, G' ∘ L, hV₀, hR₀, hG₀, hV.comp (l,s.θ') hL, hR.comp (l,s.θ') hL, ?_, ?_, ?_⟩
    · filter_upwards [hLt.eventually hchart] with p hp hu
      let s' : Stop b θ M := {s with θ' := p.2, lower := hu.1, upper := hu.2}
      exact hp (shooting_sched_mem s' hm) (s'.one_le_sched_mul_sq hQ (hm.trans s.n_le))
    · intro he
      subst m
      rw [s.sched_n] at hnorm
      have hp : Tendsto (fun u : ℝ => (l,u)) (𝓝 s.θ') (𝓝 (l,s.θ')) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto
      have hh := hp.eventually hnorm
      simpa only [Function.comp_apply, L, schedAt, sub_self, mul_zero, zpow_zero, mul_one, s.sched_n] using hh
    · intro he P hP
      subst m
      have hh := hder P (by simpa only [s.sched_n] using hP)
      simpa only [Function.comp_apply, L, schedAt, sub_self, mul_zero, zpow_zero, mul_one, s.sched_n] using hh
  choose v r' g' hv₀ hr'₀ hg₀ hv hr' hchart hh' hder using hcharts
  let V (m : ℕ) : ℝ × ℝ → ℝ := if h : m ≤ s.n then v m h else 0
  let R (m : ℕ) : ℝ × ℝ → ℝ := if h : m ≤ s.n then r' m h else 0
  let G' (m : ℕ) : ℝ × ℝ → ℝ := if h : m ≤ s.n then g' m h else 0
  have hcharts' (m : ℕ) (hm : m ≤ s.n) :
      ContinuousAt (R m) (l,s.θ') ∧
      ∀ᶠ p in 𝓝 (l,s.θ'), p.2 ∈ I →
        IsCoords b m (levelSide Q b M m) θ (schedAt b s.n p.2 m)
          (flowEnergy b Q M p.1 g m) (V m p) (R m p) (G' m p) := by
    simpa only [V, R, G', hm, dite_true] using ⟨(hr' m hm).continuousAt, hchart m hm⟩
  have hvbase (m : ℕ) (hm : m ≤ s.n) : V m (l,s.θ') = ν m l := by
    simpa only [V, hm, dite_true] using hv₀ m hm
  have hrbase (m : ℕ) (hm : m ≤ s.n) : R m (l,s.θ') = r m l := by
    simpa only [R, hm, dite_true] using hr'₀ m hm
  have hrr : R s.n (l,s.θ') = 0 := (hrbase _ le_rfl).trans hr₀
  have hcont : ContDiffAt ℝ 1 (R s.n) (l,s.θ') := by
    simpa only [R, le_rfl, dite_true] using hr' s.n le_rfl
  have hc : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => R s.n (p.2,p.1)) (s.θ',l) :=
    hcont.comp (s.θ',l) (by fun_prop)
  have heq : (fun u => R s.n (u,s.θ')) =ᶠ[𝓝 l] r s.n := by
    have hp : Tendsto (fun u : ℝ => (u,s.θ')) (𝓝 l) (𝓝 (l,s.θ')) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hS, hp.eventually (hcharts' _ le_rfl).2] with u huS huc
    exact congrArg (fun c : ℝ × ℝ × ℝ => c.2.1)
      ((hu s.n le_rfl u huS).unique (y₁ := (V s.n (u,s.θ'),R s.n (u,s.θ'),G' s.n (u,s.θ')))
        (y₂ := (ν s.n u,r s.n u,G s.n u)) (huc hsI) (hco s.n le_rfl u huS))
  have hX' := hXder.congr_of_eventuallyEq heq
  obtain ⟨Y, hY, hYbd⟩ := hTerminal (fun u => V s.n (l,u)) (hvbase _ le_rfl)
    (by simpa only [V, le_rfl, dite_true] using hder s.n le_rfl rfl)
  let q := tangentD b s.n s.θ' ^ 2
  have hτ := tau_mem_Icc s.three_le_b s.n
  have hq₀ : 0 < 1 + s.θ' * tau b s.n := by linarith only [mul_nonneg s.θ'_pos.le hτ.1]
  have hq : 0 < q := pow_pos (inv_pos.mpr hq₀) 2
  have hqinv : q⁻¹ ≤ 9 := by
    have ht := s.upper.trans hθ
    have h := mul_le_mul ht hτ.2 hτ.1 (by norm_num : (0 : ℝ) ≤ 1)
    dsimp [q, tangentD]
    rw [← inv_pow, inv_inv]
    exact (pow_le_pow_left₀ hq₀.le (show 1 + s.θ' * tau b s.n ≤ 3 by linarith only [h]) 2).trans_eq (by norm_num)
  have hv₀' : 0 < ν s.n l := (by norm_num : (0 : ℝ) < 1 / 2).trans (hν _ le_rfl).1
  have hYeq : ∀ᶠ u in 𝓝 s.θ',
      V s.n (l,u) * R s.n (l,u) * tangentD b s.n u ^ 2 =
      matrixTotal (refAvgHessian b s.n (levelSide Q b M s.n) (V s.n (l,u)) u (flowEnergy b Q M l g s.n)) -
      u * tangentD b s.n u := by
    simpa only [V, R, le_rfl, dite_true] using hh' s.n le_rfl rfl
  have hVcd : ContDiffAt ℝ 1 (fun u => V s.n (l,u)) s.θ' := by
    have hh : ContDiffAt ℝ 1 (V s.n) (l,s.θ') := by
      simpa only [V, le_rfl, dite_true] using hv s.n le_rfl
    exact hh.comp s.θ' (by fun_prop)
  have hDcd : ContDiffAt ℝ 1 (fun u => tangentD b s.n u ^ 2) s.θ' := by
    apply ContDiffAt.pow
    apply ContDiffAt.inv (by fun_prop)
    exact hq₀.ne'
  have hY' : HasDerivAt (fun u => R s.n (l,u)) (Y / (ν s.n l * q)) s.θ' := by
    have hn := mul_ne_zero hv₀'.ne' hq.ne'
    have hden := hVcd.mul hDcd
    have hval : V s.n (l,s.θ') * tangentD b s.n s.θ' ^ 2 = ν s.n l * q := by rw [hvbase _ le_rfl]
    have hzero : (matrixTotal
        (refAvgHessian b s.n (levelSide Q b M s.n) (V s.n (l,s.θ')) s.θ' (flowEnergy b Q M l g s.n)) -
        s.θ' * tangentD b s.n s.θ') = 0 := by
      rw [← hYeq.self_of_nhds, hrr, mul_zero, zero_mul]
    have hh := hY.div (hden.differentiableAt one_ne_zero).hasDerivAt (hval ▸ hn)
    refine (hh.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [hval, hzero, zero_mul, sub_zero]
      field_simp
    · have hnear := hden.continuousAt.eventually (isOpen_ne.mem_nhds (hval ▸ hn))
      filter_upwards [hnear, hYeq] with u hu he
      simp only [Pi.div_apply]
      rw [← he]
      exact ((div_eq_iff hu).2 (show _ = R s.n (l,u) * _ by ring)).symm
  obtain ⟨hcd, hwd⟩ := tangent_continue_stop s hΛ hunique hl hband hcharts'
    (fun m hm => by rw [hrbase m hm]; exact hwalls m hm) hrr hθ hX hc hX' hY'
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (by have := s.three_le_b; omega : 1 < b)
  have hI : θ / (b : ℝ) ^ 2 < θ := div_lt_self s.theta_pos (one_lt_pow₀ hb₁ (by decide))
  refine ⟨hcd, ?_⟩
  rw [hwd.derivWithin (uniqueDiffOn_Icc hI _ hsI), tangent_z_at_zero hνbare hXder hr₀]
  have hform : -(Y / (ν s.n l * q)) / X * (ν s.n l * X) - 1 = -(Y + q) / q := by
    field_simp [hX, hq.ne', hv₀'.ne']
    ring
  rw [hform, abs_div, abs_neg, abs_of_pos hq, div_eq_mul_inv]
  exact (mul_le_mul hYbd hqinv (inv_nonneg.mpr hq.le) ((abs_nonneg _).trans hYbd)).trans_eq (by ring)

end Phi44.Proofs

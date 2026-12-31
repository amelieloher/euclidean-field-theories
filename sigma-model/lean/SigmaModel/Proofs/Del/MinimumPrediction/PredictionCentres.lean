module

public import SigmaModel.Defs.Compact.Energy
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The normalised prediction as a centre field

Wherever the prediction does not vanish on the coarse chart, the normalised prediction `V ↦ hat
(PV)` is equivariant, smooth, and has bounded jets of every order. The bounds depend on the grid
and the chart. This gives a witness for the centre hypotheses of `ConditionalData.Input` in the
counterexample to the first form of `DelMinimumPrediction.Stmt`, which asked for every block
side `L ≥ 10` (P2:L3762–3765).
-/

public section

open scoped Topology

namespace SigmaModel.DelMinimumPrediction

open Compact

variable {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {K : Matrix g.X g.X ℝ}

/-- The normalised prediction, completed by `V 0` where the prediction vanishes. -/
noncomputable def predictionCentres (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (V : Config g.Y n) (x : g.X) : Sph n := by
  classical
  exact if h : g.predict φ K V x ≠ 0 then unitSpin (g.predict φ K V x) h else V 0

theorem predictionCentres_coe {V : Config g.Y n} {x : g.X} (h : g.predict φ K V x ≠ 0) :
    (predictionCentres g φ K V x : Amb n) = g.T φ K V x := by
  unfold predictionCentres
  rw [dite_eq_left h]
  rfl

private theorem predict_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config g.Y n) (x : g.X) :
    g.predict φ K (rotConfig a V) x = a (g.predict φ K V x) := by
  unfold Grid.predict
  rw [map_sum]
  exact Finset.sum_congr rfl fun Y _ => by
    rw [map_smul]
    rfl

theorem predictionCentres_rot (a : Amb n ≃ₗᵢ[ℝ] Amb n) {V : Config g.Y n}
    (h : ∀ x, g.predict φ K V x ≠ 0) :
    predictionCentres g φ K (rotConfig a V) = rotConfig a (predictionCentres g φ K V) := by
  funext x
  have h' : g.predict φ K (rotConfig a V) x ≠ 0 := by
    rw [predict_rot]
    exact fun h0 => h x (a.injective (h0.trans (map_zero a).symm))
  apply Subtype.ext
  change _ = a (predictionCentres g φ K V x : Amb n)
  rw [predictionCentres_coe h', predictionCentres_coe (h x)]
  unfold Grid.T hat
  rw [predict_rot, a.norm_map, map_smul]

/-- The prediction on ambient arrays of spins. -/
private noncomputable def linear (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (x : g.X)
    (v : g.Y → Amb n) : Amb n :=
  ∑ Y, g.P φ K x Y • hat (v Y)

private noncomputable def ambient (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (x : g.X)
    (v : g.Y → Amb n) : Amb n :=
  hat (linear φ K x v)

private def domain (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (x : g.X) : Set (g.Y → Amb n) :=
  {v | (∀ Y, v Y ≠ 0) ∧ linear φ K x v ≠ 0}

private theorem hat_smooth {v : Amb n} (hv : v ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) hat v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

private theorem linear_smooth {x : g.X} {v : g.Y → Amb n} (hv : ∀ Y, v Y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (linear φ K x) v := by
  refine ContDiffAt.sum fun Y _ => ContDiffAt.const_smul _ ?_
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : g.Y → Amb n => w Y) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.Y => Amb n) Y).contDiff.contDiffAt
  exact ContDiffAt.comp (g := hat) (f := fun w : g.Y → Amb n => w Y) v (hat_smooth (hv Y)) hp

private theorem domain_open (x : g.X) : IsOpen (domain (n := n) φ K x) := by
  have hO : IsOpen {v : g.Y → Amb n | ∀ Y, v Y ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun Y => isOpen_ne_fun (continuous_apply Y) continuous_const
  have hc : ContinuousOn (linear φ K x) {v : g.Y → Amb n | ∀ Y, v Y ≠ 0} :=
    fun v hv => (linear_smooth hv).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage hO isOpen_compl_singleton

private theorem ambient_smooth (x : g.X) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambient (n := n) φ K x) (domain φ K x) := fun _ hv =>
  ((hat_smooth hv.2).comp _ (linear_smooth hv.1)).contDiffWithinAt

private theorem predict_unit (x : g.X) {v : g.Y → Amb n} (hv : ∀ Y, v Y ≠ 0) :
    g.predict φ K (fun Y => unitSpin (v Y) (hv Y)) x = linear φ K x v := rfl

private theorem extension_eq (x : g.X) {v : g.Y → Amb n} (hv : v ∈ domain φ K x) :
    normalizedExtension (fun V : Config g.Y n => (predictionCentres g φ K V x : Amb n)) v =
      ambient φ K x v := by
  unfold normalizedExtension
  rw [dite_eq_left hv.1]
  exact predictionCentres_coe (show g.predict φ K (fun Y => unitSpin (v Y) (hv.1 Y)) x ≠ 0
    from hv.2)

private theorem extension_eventually (x : g.X) {v : g.Y → Amb n} (hv : v ∈ domain φ K x) :
    normalizedExtension (fun V : Config g.Y n => (predictionCentres g φ K V x : Amb n))
      =ᶠ[𝓝 v] ambient φ K x :=
  Filter.eventuallyEq_of_mem ((domain_open x).mem_nhds hv) fun _ hw => extension_eq x hw

private theorem unit_hat (a : Sph n) : hat (a : Amb n) = a := by
  rw [hat, show ‖(a : Amb n)‖ = 1 by simp, inv_one, one_smul]

private theorem spin_ne (a : Sph n) : (a : Amb n) ≠ 0 := norm_ne_zero_iff.mp (by simp)

private theorem linear_coe (V : Config g.Y n) (x : g.X) :
    linear φ K x (fun Y => (V Y : Amb n)) = g.predict φ K V x :=
  Finset.sum_congr rfl fun Y _ => by rw [unit_hat]

private theorem coe_mem {V : Config g.Y n} {x : g.X} (h : g.predict φ K V x ≠ 0) :
    (fun Y => (V Y : Amb n)) ∈ domain φ K x :=
  ⟨fun Y => spin_ne (V Y), by rwa [linear_coe]⟩

theorem predictionCentres_smooth {τ : ℝ}
    (h : ∀ V : Config g.Y n, V ∈ chart τ → ∀ x, g.predict φ K V x ≠ 0) (x : g.X) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun V : Config g.Y n => (predictionCentres g φ K V x : Amb n)))
      (ambientChart (chart τ)) := by
  rintro v ⟨hv, hc⟩
  have hm : v ∈ domain φ K x := ⟨hv, h _ hc x⟩
  exact (((ambient_smooth x).contDiffAt ((domain_open x).mem_nhds hm)).congr_of_eventuallyEq
    (extension_eventually x hm)).contDiffWithinAt

/-- Jets of the normalised prediction are bounded on a smaller coarse chart. -/
theorem predictionCentres_jets {τ ρ : ℝ} (hρτ : ρ < τ)
    (h : ∀ V : Config g.Y n, V ∈ chart τ → ∀ x, g.predict φ K V x ≠ 0) :
    ∃ A : ℕ → ℝ, (∀ r, 0 ≤ A r) ∧
      ∀ r, g.CentreJetBound ρ (A r) 0 (predictionCentres (n := n) g φ K) r := by
  let S : Set (g.Y → Amb n) :=
    {v | (∀ Y, ‖v Y‖ = 1) ∧ ∀ e : Bond g.coarse, ‖v e.1 - v e.tip‖ ≤ ρ}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [S, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun Y => isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun e => isClosed_le (by fun_prop) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : g.Y → Amb n)) (r := 1)).subset
        fun v hv => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun Y => (hv.1 Y).le
  have hsub (x : g.X) : S ⊆ domain φ K x := by
    intro v hv
    let V : Config g.Y n := fun Y => ⟨v Y, by rw [mem_sphere_zero_iff_norm]; exact hv.1 Y⟩
    have hV : V ∈ chart τ := fun e => (hv.2 e).trans_lt hρτ
    exact coe_mem (h V hV x)
  have hbound (x : g.X) (m : ℕ) : ∃ C : ℝ, ∀ v ∈ S,
      ‖iteratedFDeriv ℝ m (ambient φ K x) v‖ ≤ C := by
    refine hS.exists_bound_of_continuousOn (ContinuousOn.mono ?_ (hsub x))
    have hc := (ambient_smooth (n := n) (φ := φ) (K := K) x).continuousOn_iteratedFDerivWithin
      (m := m) (by exact_mod_cast le_top) (domain_open x).uniqueDiffOn
    exact hc.congr fun v hv => (iteratedFDerivWithin_of_isOpen m (domain_open x) hv).symm
  choose C hC using hbound
  refine ⟨fun r => ∑ x, ∑ m ∈ Finset.range (r + 1), max 0 (C x m),
    fun r => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun m _ => le_max_left _ _,
    fun r V hV x m _ hm I v hv => ?_⟩
  have hmem : (fun Y => (V Y : Amb n)) ∈ S :=
    ⟨fun Y => by simp, fun e => (hV e).le⟩
  have hjet : jet (fun W : Config g.Y n => (predictionCentres g φ K W x : Amb n)) V I v =
      iteratedFDeriv ℝ m (ambient φ K x) (fun Y => (V Y : Amb n))
        (fun j => Pi.single (I j) (v j)) := by
    unfold jet
    rw [((extension_eventually x (hsub x hmem)).iteratedFDeriv ℝ m).eq_of_nhds]
  rw [hjet, neg_zero, zero_mul, Real.exp_zero, mul_one]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hprod : ∏ j, ‖(Pi.single (I j) (v j) : g.Y → Amb n)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
      rw [Pi.norm_single]
      exact hv j
  refine (mul_le_of_le_one_right (norm_nonneg _) hprod).trans ((hC x m _ hmem).trans ?_)
  refine (le_max_right 0 _).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ m ∈ Finset.range (r + 1),
    max 0 (C x m)) (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (Finset.mem_univ x))
  exact Finset.single_le_sum (f := fun m => max 0 (C x m)) (fun _ _ => le_max_left _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

end SigmaModel.DelMinimumPrediction

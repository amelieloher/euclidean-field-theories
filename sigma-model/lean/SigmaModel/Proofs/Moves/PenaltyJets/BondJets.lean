module

public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import SigmaModel.Proofs.Compact.Truncation.SmoothNorm
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Moves.PenaltyJets.AffineJets
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Jets of the chord penalty, bond by bond (P2:L891–897, L1186)

The penalty `d.V` is a sum over nearest-neighbour bonds of one smooth function of the two
spins at the ends. Its jets are the sums of the bond jets, which are uniformly bounded.
-/

public section

open Set Filter SigmaModel.Compact
open scoped Topology

namespace SigmaModel.CompactPenaltyRegularity

/-- The penalty of one bond as a function of the two ambient spins. -/
noncomputable def bondTerm (d : Tests) (n : ℕ) : Amb n × Amb n → ℝ :=
  (fun y : Amb n => d.B d.δ ‖y‖) ∘ fun z => hat z.1 - hat z.2

theorem bondTerm_apply (d : Tests) (n : ℕ) (z : Amb n × Amb n) :
    bondTerm d n z = d.B d.δ ‖hat z.1 - hat z.2‖ := by
  simp [bondTerm]

/-- The linear map reading the two ends of a bond. -/
noncomputable def readBond {R : ℕ} (n : ℕ) (e : Bond R) :
    (Site R R → Amb n) →L[ℝ] Amb n × Amb n :=
  (ContinuousLinearMap.proj e.1).prod (ContinuousLinearMap.proj e.tip)

@[simp] theorem readBond_apply {R n : ℕ} (e : Bond R) (v : Site R R → Amb n) :
    readBond n e v = (v e.1, v e.tip) := by
  simp [readBond]

/-- The pairs of nonzero ambient spins. -/
def nonzeroPairs (n : ℕ) : Set (Amb n × Amb n) := {z | z.1 ≠ 0 ∧ z.2 ≠ 0}

theorem isOpen_nonzeroPairs (n : ℕ) : IsOpen (nonzeroPairs n) :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

private theorem hat_smooth {n : ℕ} {z : Amb n} (hz : z ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ENat)) hat z := by
  unfold hat
  exact ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

private theorem penalty_norm (d : Tests) (hδ : 0 < d.δ) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun z : Amb n => d.B d.δ ‖z‖) := by
  refine smooth_norm_comp (E := Amb n) (f := d.B d.δ) (penalty_smooth d d.δ)
    (r := Real.sqrt d.δ) (Real.sqrt_pos.2 hδ) (fun t ht ht' => ?_)
  apply penalty_zero d hδ
  have h := Real.sq_sqrt hδ.le
  nlinarith

private theorem chordVec_smooth (n : ℕ) :
    ContDiffOn ℝ (↑(⊤ : ENat)) (fun w : Amb n × Amb n => hat w.1 - hat w.2)
      (nonzeroPairs n) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have h₁ : ContDiffAt ℝ (↑(⊤ : ENat)) (fun w : Amb n × Amb n => hat w.1) z :=
    ContDiffAt.comp (g := @hat n) (f := Prod.fst) z (hat_smooth hz.1) contDiffAt_fst
  have h₂ : ContDiffAt ℝ (↑(⊤ : ENat)) (fun w : Amb n × Amb n => hat w.2) z :=
    ContDiffAt.comp (g := @hat n) (f := Prod.snd) z (hat_smooth hz.2) contDiffAt_snd
  exact h₁.sub h₂

theorem bondTerm_smooth (d : Tests) (hδ : 0 < d.δ) (n : ℕ) :
    ContDiffOn ℝ (↑(⊤ : ENat)) (bondTerm d n) (nonzeroPairs n) :=
  (penalty_norm d hδ n).comp_contDiffOn (chordVec_smooth n)

/-- The bond jets through order four are bounded on pairs of unit spins. -/
theorem exists_bondTerm_bound (d : Tests) (hδ : 0 < d.δ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : Sph n, ∀ m ≤ 4,
      ‖iteratedFDeriv ℝ m (bondTerm d n) ((u : Amb n), (v : Amb n))‖ ≤ M := by
  have hK : IsCompact (Metric.sphere (0 : Amb n) 1 ×ˢ Metric.sphere (0 : Amb n) 1) :=
    (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hsub : Metric.sphere (0 : Amb n) 1 ×ˢ Metric.sphere (0 : Amb n) 1 ⊆ nonzeroPairs n := by
    intro z hz
    exact ⟨ne_zero_of_mem_unit_sphere ⟨z.1, hz.1⟩, ne_zero_of_mem_unit_sphere ⟨z.2, hz.2⟩⟩
  obtain ⟨M, hM, h⟩ := PenaltyJets.exists_iteratedFDeriv_bound (isOpen_nonzeroPairs n)
    (bondTerm_smooth d hδ n) hK hsub 4
  exact ⟨M, hM, fun u v m hm =>
    h ((u : Amb n), (v : Amb n)) (Set.mk_mem_prod u.2 v.2) m hm⟩

/-- The jet of one bond term at a configuration. -/
noncomputable def bondJet {R n : ℕ} (d : Tests) (q : Config (Site R R) n) (e : Bond R) {m : ℕ}
    (I : Fin m → Site R R) (v : Fin m → Amb n) : ℝ :=
  iteratedFDeriv ℝ m (bondTerm d n) ((q e.1 : Amb n), (q e.tip : Amb n))
    (fun i => ((Pi.single (I i) (v i) : Site R R → Amb n) e.1,
      (Pi.single (I i) (v i) : Site R R → Amb n) e.tip))

/-- A jet of the penalty is `ζ` times the sum of the bond jets. -/
theorem jet_V {R n : ℕ} [NeZero R] (d : Tests) (hδ : 0 < d.δ) (q : Config (Site R R) n)
    {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n) :
    jet (d.V : Config (Site R R) n → ℝ) q I v = d.ζ * ∑ e : Bond R, bondJet d q e I v := by
  let x : Site R R → Amb n := fun y => (q y : Amb n)
  have hx (y : Site R R) : x y ≠ 0 := ne_zero_of_mem_unit_sphere (q y)
  have hne : ∀ᶠ u : Site R R → Amb n in 𝓝 x, ∀ y, u y ≠ 0 := by
    rw [Filter.eventually_all]
    intro y
    exact (continuous_apply y).continuousAt.eventually_ne (hx y)
  have hev : normalizedExtension (d.V : Config (Site R R) n → ℝ) =ᶠ[𝓝 x]
      fun u => ∑ e : Bond R, d.ζ • bondTerm d n (readBond n e u) := by
    filter_upwards [hne] with u hu
    simp [normalizedExtension, hu, Tests.V, chord, unitSpin, bondTerm_apply, Finset.mul_sum]
  have hmem (e : Bond R) : readBond n e x ∈ nonzeroPairs n := ⟨hx e.1, hx e.tip⟩
  have hsm (e : Bond R) : ContDiffAt ℝ (↑(⊤ : ENat)) (fun u => bondTerm d n (readBond n e u)) x :=
    ((bondTerm_smooth d hδ n).contDiffAt
      ((isOpen_nonzeroPairs n).mem_nhds (hmem e))).comp x (readBond n e).contDiff.contDiffAt
  have hder (e : Bond R) : iteratedFDeriv ℝ m (fun u => d.ζ • bondTerm d n (readBond n e u)) x =
      d.ζ • (iteratedFDeriv ℝ m (bondTerm d n) (readBond n e x)).compContinuousLinearMap
        (fun _ => readBond n e) := by
    rw [iteratedFDeriv_const_smul_apply' ((hsm e).of_le (by exact_mod_cast le_top))]
    have h := PenaltyJets.iteratedFDeriv_comp_affine_of_isOpen (isOpen_nonzeroPairs n)
      (bondTerm_smooth d hδ n) (readBond n e) 0 x (by rw [zero_add]; exact hmem e) m
    simp only [zero_add] at h
    rw [h]
  unfold jet
  rw [(hev.iteratedFDeriv ℝ m).self_of_nhds,
    iteratedFDeriv_fun_sum_apply fun e _ =>
      ((hsm e).const_smul d.ζ).of_le (by exact_mod_cast le_top)]
  rw [sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hder e]
  rfl

theorem abs_bondJet_le {R n : ℕ} (d : Tests) (q : Config (Site R R) n) (e : Bond R) {m : ℕ}
    (I : Fin m → Site R R) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) {M : ℝ}
    (hM : ‖iteratedFDeriv ℝ m (bondTerm d n) ((q e.1 : Amb n), (q e.tip : Amb n))‖ ≤ M) :
    |bondJet d q e I v| ≤ M := by
  have h1 (i : Fin m) (y : Site R R) : ‖(Pi.single (I i) (v i) : Site R R → Amb n) y‖ ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs
    · exact hv i
    · simp
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hM
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => max_le (h1 i e.1) (h1 i e.tip)

/-- A bond jet vanishes unless all differentiated sites are ends of the bond. -/
theorem bondJet_eq_zero {R n : ℕ} (d : Tests) (q : Config (Site R R) n) (e : Bond R) {m : ℕ}
    (I : Fin m → Site R R) (v : Fin m → Amb n) (i : Fin m) (h₁ : I i ≠ e.1)
    (h₂ : I i ≠ e.tip) : bondJet d q e I v = 0 := by
  refine ContinuousMultilinearMap.map_coord_zero _ i ?_
  rw [Pi.single_eq_of_ne h₁.symm, Pi.single_eq_of_ne h₂.symm]
  rfl

theorem bondJet_congr {R n : ℕ} (d : Tests) {q q' : Config (Site R R) n} (e : Bond R) {m : ℕ}
    (I : Fin m → Site R R) (v : Fin m → Amb n) (h₁ : q e.1 = q' e.1) (h₂ : q e.tip = q' e.tip) :
    bondJet d q e I v = bondJet d q' e I v := by
  unfold bondJet
  rw [h₁, h₂]

end SigmaModel.CompactPenaltyRegularity

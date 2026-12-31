module

public import SigmaModel.Proofs.Step.Nominal.EnergyRows
public import SigmaModel.Proofs.Step.Nominal.PolyBudget

/-! The exponential away budget for the nominal energy, L2070–L2074 and L2092. -/

public section

namespace SigmaModel.Nominal

open Classical Tools LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

@[expose] noncomputable def energyType : TermFamily ℝ n Lattice :=
  groupedTerms (fun (Y : Lattice) (l : EnergyLabel) => polyKey R Y (energyDisplacements Y l))
    (fun Y l => R.squareAvg Y l.1 l.2.1 l.2.2)

theorem energy_type_bounds (n : ℕ) (s c B c₀ : ℝ) (hs : 0 ≤ s) (hc : 0 < c)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (R : Restoration 𝕜 n)
      (u : ℝ) (M : ℕ), 0 < u → u ≤ 1 → 0 < M → 1024*s ≤ c*M →
      R.geom.c₀ = c₀ →
      (∀ (e : EdgeOf Lattice) (S : Finset (EdgeOf Lattice)), ∑ f ∈ S,
        Real.exp (c*euclNorm (e.1-f.1)) *
          |R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2| ≤ B) →
      (energyType R).IsLocal Periods.plane 8 u ∧
        (energyType R).NormLe Periods.plane 8 M u s (C*u^2) ∧
        ((energyType R).away Periods.plane M).NormLe Periods.plane 8 M u s
          (C*u^2*Real.exp (-c*M/256)) := by
  obtain ⟨J, hJ, hjet⟩ := square_uniform_jet n
  obtain ⟨D, hD, hpoly⟩ := FarPrediction.polynomial_le_exp
    (show 0 < c / 16 by positivity) 70
  let C₀ := 9*J*32^64*D*Real.exp s
  let A := 4 * Real.exp (2*c) * (|c₀|+B^2)
  let C := max 1 (C₀*A)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C, le_max_left _ _, ?_⟩
  intro 𝕜 _ R u M hu hu₁ hM hcut hc₀ hrows
  let key (Y : Lattice) (l : EnergyLabel) := polyKey R Y (energyDisplacements Y l)
  let f (Y : Lattice) (l : EnergyLabel) := R.squareAvg Y l.1 l.2.1 l.2.2
  let N (Y : Lattice) (l : EnergyLabel) :=
    9 * ((1 + 32*(polyRadius (energyDisplacements Y l) : ℝ))^8)^8 *
      (J*u^2*(polyRadius (energyDisplacements Y l) : ℝ)^2*|energyCoeff R Y l|)
  have hn Y l : 0 ≤ N Y l := by dsimp [N]; positivity
  have hl Y l : DependsOn (f Y l) (Periods.plane.sites (key Y l).2 : Set Lattice) :=
    square_local R Y l
  have hi Y l (g : Amb n ≃ₗᵢ[ℝ] Amb n) q : f Y l (rotConfig g q) = f Y l q :=
    square_invariant R Y l g q
  have hJt Y l q hq := hjet 𝕜 R Y l u q hu.le hu₁ hq
  have hd Y l q hq m (Z : Fin m → Lattice → Skew n) := (hJt Y l q hq).1 m Z
  have hj Y l : Periods.plane.JetLe 8 u Y (key Y l).2 (f Y l) (N Y l) := by
    refine jetLe_mono (jetLe_of_local_jetAt Periods.plane (o := Y) hu.le
      (show 1 ≤ (1+32*(polyRadius (energyDisplacements Y l) : ℝ))^8 from
        one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
      ?_ (hl Y l) (hJt Y l) ?_) ?_
    · intro x hx
      have h := graph_dist_le R Y (energyDisplacements Y l) hx
      gcongr
      exact_mod_cast h
    · positivity
    · norm_num [N]
  have hk Y l : Y ∈ Periods.plane.sites (key Y l).2 ∧
      Periods.plane.sites (key Y l).2 ⊆ (key Y l).1 ∧
      Periods.plane.Connected (key Y l).1 :=
    ⟨ChangeBoundsProof.graph_anchor R Y _, Finset.Subset.refl _,
      ChangeBoundsProof.graph_connected R Y _⟩
  have hmass Y : Summable (energyMass R c Y) ∧ ∑' l, energyMass R c Y l ≤ A := by
    simpa [A, hc₀] using energy_mass_bound R hc.le hB hrows Y
  have hm0 Y l : 0 ≤ energyMass R c Y l := by unfold energyMass; positivity
  have hpoint Y l :
      Real.exp (s * Periods.plane.load M (key Y l).1) * N Y l ≤
        C₀*u^2*energyMass R c Y l * Real.exp (-c*polyRadius (energyDisplacements Y l)/8) := by
    let t : ℝ := polyRadius (energyDisplacements Y l)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hload := load_weight R Y (energyDisplacements Y l) hs hM
      (σ := c/2) (by linarith)
    have hpoly' : (1+t)^70 ≤ D*Real.exp ((c/2)/8*t) := by
      simpa only [show (c/2)/8 = c/16 by ring] using hpoly t ht
    have h := graph_weight_decay (σ := c/2) (U := u^2) (a := |energyCoeff R Y l|)
      (k := 2) (by positivity) (zero_le_one.trans hJ) hD.le (by positivity)
      (abs_nonneg _) ht (Real.exp_nonneg _) (by decide) hpoly' hload
    rw [show (c/2)*t/2 = c*t/4 by ring,
      show -(c/2)*t/4 = -c*t/8 by ring] at h
    exact h
  have hm Y (S : Finset EnergyLabel) : ∑ l ∈ S, energyMass R c Y l ≤ A :=
    ((hmass Y).1.sum_le_tsum S (fun l _ => hm0 Y l)).trans (hmass Y).2
  have hbase : C₀*u^2*A ≤ C*u^2 := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hboth Y := source_sum_bounds
      (fun l => Real.exp (s * Periods.plane.load M (key Y l).1)) (N Y)
      (energyMass R c Y) (fun l => (polyRadius (energyDisplacements Y l) : ℝ))
      (fun l => (key Y l).1 ⊆ Periods.plane.ball M Y ∧
        (key Y l).2 ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y))
      (a := c/8) (D := C₀*u^2) (R := (M : ℝ)/32)
      (by positivity) (by positivity) (hm0 Y) (fun _ => by positivity) (hm Y)
      (fun l => by convert hpoint Y l using 1; congr 1; ring) (by
        intro l he
        have hR : M ≤ 32*polyRadius (energyDisplacements Y l) := by
          by_contra hn
          exact he (graph_inside R Y _ (by omega))
        have hR' : (M : ℝ) ≤ 32*polyRadius (energyDisplacements Y l) := by exact_mod_cast hR
        linarith)
  have hsum Y S := (hboth Y S).1.trans hbase
  have htail Y S := (hboth Y S).2.trans (by
    have h := mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg (-c*(M:ℝ)/256))
    convert h using 1; congr 1; ring)
  have hb := grouped_tested hu hs key f N hn hsum hk hl hi hd hj
  refine ⟨hb.1, hb.2, grouped_away_norm hu hs key f N hn ?_ hl hd hj⟩
  intro Y S
  refine (le_of_eq ?_).trans (htail Y S)
  apply Finset.sum_congr rfl
  intro l _
  by_cases he : (key Y l).1 ⊆ Periods.plane.ball M Y ∧
      (key Y l).2 ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y)
  · simp [he]
  · simp [he]

end SigmaModel.Nominal




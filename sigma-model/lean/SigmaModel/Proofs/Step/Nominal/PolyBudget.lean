module

public import SigmaModel.Proofs.Step.Nominal.PolyJets
public import SigmaModel.Proofs.Step.Nominal.Grouping
public import SigmaModel.Proofs.Exp.PolynomialTerms.Coefficients
public import SigmaModel.Proofs.Step.Nominal.GraphWeight
public import SigmaModel.Proofs.Step.ChangeBounds.GeometryTools

/-! Exponentially weighted polynomial budgets, including the away keys (L2086–L2092). -/

public section

namespace SigmaModel.Nominal

open Classical LocSiteSums Tools ExpPolynomialTerms

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

@[expose] noncomputable def polyKey {h : ℕ} (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0) :
    Finset Lattice × Finset (EdgeOf Lattice) :=
  (Periods.plane.sites (R.graph Y d), R.graph Y d)

@[expose] noncomputable def polyType (p : ℕ × ℕ) : TermFamily ℝ n Lattice :=
  groupedTerms (polyKey R) (fun Y d V =>
    R.poly p.1 p.2 d * polyTermOn R.sym d (toPlane Y) (Periods.plane.extend V))

theorem graph_inside {h M : ℕ} (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0)
    (hM : 32 * polyRadius d ≤ M) :
    (polyKey R Y d).1 ⊆ Periods.plane.ball M Y ∧
      (polyKey R Y d).2 ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y) := by
  have hs : Periods.plane.sites (R.graph Y d) ⊆ Periods.plane.ball M Y := by
    intro x hx
    apply ResidualWalks.projected_ball_mem Periods.plane
    rw [ObsLoads.graphDist_symm]
    exact_mod_cast (graph_dist_le R Y d hx).trans hM
  exact ⟨hs, ChangeBoundsProof.bondsIn_of_sites_subset Periods.plane hs⟩

theorem load_weight {h M : ℕ} (Y : Lattice) (d : Fin h → Site 0 0 × Site 0 0)
    {s σ : ℝ} (hs : 0 ≤ s) (hM : 0 < M) (hcut : 512*s ≤ σ*M) :
    Real.exp (s * Periods.plane.load M (polyKey R Y d).1) ≤
      Real.exp s * Real.exp (σ * polyRadius d / 8) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl := graph_load_le R Y d hM
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hc : 64*s / (M : ℝ) ≤ σ/8 := by
    apply (div_le_iff₀ hm).mpr
    linarith
  calc
    _ ≤ s*(1+64*polyRadius d/M) := mul_le_mul_of_nonneg_left hl hs
    _ = s + (64*s/M)*polyRadius d := by ring
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (polyRadius d))]

/-- All polynomial terms of a given degree have one common budget at rate σ, and the
outside-ball budget gains a factor exponential in the ball radius. -/
theorem poly_type_bounds (n : ℕ) (s σ : ℝ) (hs : 0 ≤ s) (hσ : 0 < σ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (R : Restoration 𝕜 n)
      (A u : ℝ) (M : ℕ), 0 ≤ A → 0 < u → u ≤ 1 → 0 < M → 512*s ≤ σ*M →
      (R.sym = Finset.univ ∨ R.sym = turnCodes) →
      CoefBound R.poly (fun _ _ => σ) A → ∀ p ∈ polyOrders,
      (polyType R p).IsLocal Periods.plane 8 u ∧
      (polyType R p).NormLe Periods.plane 8 M u s (C*A*u^(2*p.2)) ∧
      ((polyType R p).away Periods.plane M).NormLe Periods.plane 8 M u s
        (C*A*u^(2*p.2)*Real.exp (-σ*M/128)) := by
  obtain ⟨J, hJ, hjet⟩ := poly_uniform_jet n
  obtain ⟨D, hD, hpoly⟩ := FarPrediction.polynomial_le_exp
    (show 0 < σ / 8 by positivity) 70
  let C₀ := 9*J*32^64*D*Real.exp s
  let C := max 1 (C₀ * Real.exp σ)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨C, le_max_left _ _, ?_⟩
  intro 𝕜 _ R A u M hA hu hu₁ hM hcut hsym hcoef p hp
  have hh : 1 ≤ p.2 ∧ p.2 ≤ 3 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  let key := polyKey R (h := p.2)
  let f (Y : Lattice) (d : Fin p.2 → Site 0 0 × Site 0 0) (V : Config Lattice n) :=
    R.poly p.1 p.2 d * polyTermOn R.sym d (toPlane Y) (Periods.plane.extend V)
  let N (_ : Lattice) (d : Fin p.2 → Site 0 0 × Site 0 0) :=
    9 * ((1 + 32*(polyRadius d : ℝ))^8)^8 *
      (|R.poly p.1 p.2 d| * (J*u^(2*p.2)*(polyRadius d : ℝ)^6*displacementProduct d))
  have hdisp (d : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ displacementProduct d := by
    unfold displacementProduct
    positivity
  have hn Y d : 0 ≤ N Y d := by
    have := hdisp d
    dsimp [N]
    positivity
  have hl Y d : DependsOn (f Y d) (Periods.plane.sites (key Y d).2 : Set Lattice) := by
    intro q v hq
    exact congrArg (R.poly p.1 p.2 d * ·) (graph_local R hh.1 hsym Y d hq)
  have hi Y d (g : Amb n ≃ₗᵢ[ℝ] Amb n) q : f Y d (rotConfig g q) = f Y d q := by
    unfold f
    congr 1
    exact (PolyTerms.proof n p.2 R.sym d (toPlane Y) hh.1 hsym).2.1 g
      (Periods.plane.extend q)
  have hJt Y d V (hV : ∀ e ∈ (key Y d).2, ‖Periods.plane.diff V e‖ < 4*u) :
      JetAt 8 u (f Y d) V
        (|R.poly p.1 p.2 d| * (J*u^(2*p.2)*(polyRadius d : ℝ)^6*displacementProduct d)) :=
    jetAt_smul (hjet 𝕜 R hh.1 hh.2 Y d u V hu.le hu₁ hV) _
  have hd Y d V hV m (Z : Fin m → Lattice → Skew n) :=
    (hJt Y d V hV).1 m Z
  have hj Y d : Periods.plane.JetLe 8 u Y (key Y d).2 (f Y d) (N Y d) := by
    refine jetLe_mono (jetLe_of_local_jetAt Periods.plane (o := Y) hu.le
      (show 1 ≤ (1+32*(polyRadius d : ℝ))^8 from
        one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
      ?_ (hl Y d) (hJt Y d) ?_) ?_
    · intro x hx
      have h := graph_dist_le R Y d hx
      gcongr
      exact_mod_cast h
    · have := hdisp d
      positivity
    · norm_num [N]
  have hk Y d : Y ∈ Periods.plane.sites (key Y d).2 ∧
      Periods.plane.sites (key Y d).2 ⊆ (key Y d).1 ∧
      Periods.plane.Connected (key Y d).1 :=
    ⟨ChangeBoundsProof.graph_anchor R Y d, Finset.Subset.refl _,
      ChangeBoundsProof.graph_connected R Y d⟩
  have hmass := mass_bound hcoef p hp
  have hm0 (d : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ mass R.poly p σ d :=
    mul_nonneg (charge_nonneg _ _ _) (Real.exp_nonneg _)
  have hpoint Y d :
      Real.exp (s * Periods.plane.load M (key Y d).1) * N Y d ≤
        C₀*u^(2*p.2)*mass R.poly p σ d * Real.exp (-σ*polyRadius d/4) := by
    let t : ℝ := polyRadius d
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hN' : N Y d = 9*((1+32*t)^8)^8*(J*u^(2*p.2)*t^6*charge R.poly p d) := by
      dsimp [N, charge, t]
      ring
    rw [hN']
    exact graph_weight_decay hσ (zero_le_one.trans hJ) hD.le (by positivity)
      (charge_nonneg _ _ _) ht (Real.exp_nonneg _) le_rfl (hpoly t ht)
      (load_weight R Y d hs hM hcut)
  have hsumMass (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
      ∑ d ∈ S, mass R.poly p σ d ≤ Real.exp σ*A :=
    (hmass.1.sum_le_tsum S (fun d _ => hm0 d)).trans hmass.2
  have hbase : C₀*u^(2*p.2)*(Real.exp σ*A) ≤ C*A*u^(2*p.2) := by
    rw [show C₀*u^(2*p.2)*(Real.exp σ*A) =
      (C₀*Real.exp σ)*A*u^(2*p.2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) hA) (by positivity)
  have hboth Y := source_sum_bounds
      (fun d => Real.exp (s * Periods.plane.load M (key Y d).1)) (N Y)
      (mass R.poly p σ) (fun d => (polyRadius d : ℝ))
      (fun d => (key Y d).1 ⊆ Periods.plane.ball M Y ∧
        (key Y d).2 ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y))
      (a := σ/4) (D := C₀*u^(2*p.2)) (R := (M : ℝ)/32)
      (by positivity) (by positivity) hm0 (fun _ => by positivity) hsumMass
      (fun d => by convert hpoint Y d using 1; congr 1; ring) (by
        intro d hd
        have hR : M ≤ 32*polyRadius d := by
          by_contra hn
          exact hd (graph_inside R Y d (by omega))
        have hR' : (M : ℝ) ≤ 32*polyRadius d := by exact_mod_cast hR
        linarith)
  have hsum Y S := (hboth Y S).1.trans hbase
  have htail Y S := (hboth Y S).2.trans (by
    have h := mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg (-σ*(M:ℝ)/128))
    convert h using 1; congr 1; ring)
  have hb := grouped_tested hu hs key f N hn hsum hk hl hi hd hj
  refine ⟨hb.1, hb.2, grouped_away_norm hu hs key f N hn ?_ hl hd hj⟩
  intro Y S
  refine (le_of_eq ?_).trans (htail Y S)
  apply Finset.sum_congr rfl
  intro d _
  by_cases he : (key Y d).1 ⊆ Periods.plane.ball M Y ∧
      (key Y d).2 ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y)
  · simp [he]
  · simp [he]

end SigmaModel.Nominal




module

public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Moments
public import SigmaModel.Proofs.Stiff.RegularSize.GraphResponse
import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
import SigmaModel.Proofs.Euclid.TreeSums.Geometry
import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleChain

/-! # Spatial decay for both free energies, P2:L2674–2677. -/

public section

namespace SigmaModel.RegularWallFreeEnergy

open MeasureTheory Compact Stiff Finset GaussianFreeEnergy
open scoped ENNReal NNReal

noncomputable section

/-- The coarse spatial exponent supplied by the Euclidean response estimate. -/
abbrev responseRate (γ a B r : ℝ) : ℝ := min r (min a (Real.sqrt (γ/(2*(B+1))))) / 32

theorem responseRate_pos {γ a B r : ℝ}
    (hγ : 0 < γ) (ha : 0 < a) (hB : 0 ≤ B) (hr : 0 < r) :
    0 < responseRate γ a B r := by dsimp [responseRate]; positivity

private theorem diameter_of_ofFn {R m : ℕ} (I : Fin m → Site R R) :
    let _ := CompactMinimumTools.siteMetric R
    euclidDiameter (List.ofFn I) = (diameter I : ℝ) := by
  let _ := CompactMinimumTools.siteMetric R
  dsimp only
  apply le_antisymm
  · refine EuclidTreeSums.diameter_le _ _ (Nat.cast_nonneg _) ?_
    intro x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    change (siteDist (I i) (I j) : ℝ) ≤ _
    exact_mod_cast RegularJetEstimate.siteDist_le_diameter' I i j
  · have hn := EuclidTreeSums.diameter_nonneg (List.ofFn I)
    refine (Nat.cast_le.mpr (CompactQuartic.diameter_le I (fun i j =>
      (Nat.le_floor_iff hn).mpr ?_))).trans (Nat.floor_le hn)
    change dist (I i) (I j) ≤ euclidDiameter (List.ofFn I)
    exact EuclidTreeSums.dist_le_diameter
      (List.mem_ofFn.mpr ⟨i, rfl⟩) (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- A uniform diameter envelope for the derivatives of the free energy through seven. -/
theorem free_energy_decay {γ a B r A : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hB : 0 ≤ B)
    (hr : 0 < r) (hA : 0 ≤ A) (d L : ℕ) (hL : 0 < L) :
    ∃ C > 0, ∀ (g : Grid), g.Legal → g.L = L →
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (site : κ → g.Y)
    {b : ℝ} {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords g.X d → ℝ} {θ : κ → ℝ},
    0 < b → EuclidFamily U W (γ/(L : ℝ)^2) → θ ∈ U → ConditionalRange a B (W θ) →
    let _ := CompactMinimumTools.siteMetric g.coarse
    (∀ (J : List κ) (C : List (EuclidCoord g.X d)),
      1 ≤ J.length + C.length → J.length + C.length ≤ 7 →
        MemLp (euclidJet W J C θ) (14 : ℝ≥0∞) (euclidLaw b (W θ)) ∧
          euclidLp (euclidLaw b (W θ)) 14 (euclidJet W J C θ) ≤
            A * Real.exp (-r * euclidDiameter (J.map site ++ C.map (g.index ∘ Prod.fst)))) →
    ∀ {m : ℕ}, 1 ≤ m → m ≤ 7 → ∀ label : Fin m → κ,
      |euclidParamPartial (fun u => euclidFreeEnergy b (W u)) (List.ofFn label) θ| ≤
        C * Real.exp (-responseRate γ a B r * diameter (site ∘ label)) := by
  classical
  let s := min r (min a (Real.sqrt (γ/(2*(B+1)))))
  let Q := 1 + ((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (s/32)
  let P := (d : ℝ)^2 * (2/(γ/(L : ℝ)^2)) * Real.exp (2*s) * Q^2
  let T (m : ℕ) := (∑ n ∈ Icc 2 (2*m), (n : ℝ)^(n+m)*P^(n-1)*A^n) +
    (∑ n ∈ Icc 2 (2*m), (n : ℝ)^(n+m)*P^(n-1)*A^(n-1))*A
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hT (m : ℕ) : 0 ≤ T m := by dsimp [T]; positivity
  let C := 1 + A + ∑ m ∈ range 8, T m
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g hg hLg κ _ _ site b U W θ hb hW hθ hRange _ hJet m hm hm₇ label
  let _ := CompactMinimumTools.siteMetric g.coarse
  have hprob := (EuclidNormalize.proof d _ b (W θ) hb (hW.2.1 θ hθ)).2.2.1
  let _ := hprob
  let ℓ := List.ofFn label
  obtain ⟨hμ, hval⟩ := hJet ℓ [] (by simpa [ℓ]) (by simpa [ℓ])
  have hdiam : euclidDiameter (ℓ.map site) = diameter (site ∘ label) := by
    simpa only [ℓ, List.map_ofFn] using diameter_of_ofFn (site ∘ label)
  let expD := Real.exp (-responseRate γ a B r * diameter (site ∘ label))
  have hrate : responseRate γ a B r ≤ r := by
    change s / 32 ≤ r
    have hs : 0 ≤ s := by dsimp [s]; positivity
    exact (div_le_self hs (by norm_num)).trans (min_le_left _ _)
  have hbare : |∫ z, euclidJet W ℓ [] θ z ∂euclidLaw b (W θ)| ≤ A * expD := by
    refine (abs_integral_le_euclidLp (by norm_num) hμ).trans (hval.trans ?_)
    simp only [List.map_nil, List.append_nil, hdiam]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Nat.cast_nonneg _))) hA
  have hC' : A + T m ≤ C := by
    have hs : T m ≤ ∑ i ∈ range 8, T i := single_le_sum (fun i _ => hT i)
      (mem_range.mpr (by omega))
    dsimp [C]
    linarith
  have hedged : |euclidParamPartial (fun u => euclidFreeEnergy b (W u)) ℓ θ -
      (∫ z, euclidJet W ℓ [] θ z ∂euclidLaw b (W θ))| ≤ T m * expD := by
    by_cases h : 2 ≤ m
    · let env (J : List κ) (C : List g.X) :=
        A * Real.exp (-r * euclidDiameter (J.map site ++ C.map g.index))
      have hp : 2*(m : ℝ≥0) ≤ 14 := by
        have h' : (m : ℝ≥0) ≤ 7 := by exact_mod_cast hm₇
        exact le_trans (mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ≥0) ≤ 2))
          (by norm_num)
      have hp' : ((2*(m : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤ 14 := by exact_mod_cast hp
      have hjet : EuclidJetBound b W θ m (2*(m : ℝ≥0)) env := by
        refine ⟨fun J C => by dsimp [env]; positivity, ?_, ?_⟩
        · intro J J' C C' hJ hC
          dsimp only [env]
          rw [RegularSizeEstimate.euclidDiameter_eq_of_mem _ _
            (fun x => ((hJ.map site).append (hC.map g.index)).mem_iff)]
        · intro J D hJ hD
          obtain ⟨hM, hB⟩ := hJet J D hJ (hD.trans hm₇)
          refine ⟨hM.mono_exponent hp', (euclidLp_mono' hp hM).trans ?_⟩
          simpa only [env, List.map_map] using hB
      have ht := RegularSizeEstimate.graph_free_energy_response (d := d) (L := L)
        h (hm₇.trans (by decide)) hγ ha hB hr g hg hLg site hb hW θ hθ hRange
        label env (fun _ _ => A) A A A hjet (fun _ _ => hA) (fun _ _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) hA hA hA
      simpa only [ℓ, T, P, Q, s, expD, responseRate] using ht
    · have hm₁ : m = 1 := by omega
      subst m
      have h₁ := (EuclidLogDerivative.proof d _ b U W hb hW).2 θ hθ (label 0)
      have hℓ : ℓ = [label 0] := by simp [ℓ, List.ofFn_succ]
      rw [hℓ, euclidParamPartial, euclidParamPartial, h₁, sub_self, abs_zero]
      exact mul_nonneg (hT _) (Real.exp_nonneg _)
  calc
    _ ≤ |euclidParamPartial (fun u => euclidFreeEnergy b (W u)) ℓ θ -
        (∫ z, euclidJet W ℓ [] θ z ∂euclidLaw b (W θ))| +
          |∫ z, euclidJet W ℓ [] θ z ∂euclidLaw b (W θ)| :=
      (by
        nth_rw 1 [← sub_add_cancel
          (euclidParamPartial (fun u => euclidFreeEnergy b (W u)) ℓ θ)
          (∫ z, euclidJet W ℓ [] θ z ∂euclidLaw b (W θ))]
        exact abs_add_le _ _)
    _ ≤ T m * expD + A * expD := add_le_add hedged hbare
    _ ≤ _ := by
      rw [← add_mul, add_comm (T m) A]
      exact mul_le_mul_of_nonneg_right hC' (Real.exp_nonneg _)

end

end SigmaModel.RegularWallFreeEnergy




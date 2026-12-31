module

public import SigmaModel.Proofs.Stiff.RegularSize.MixedEnvelope
public import SigmaModel.Proofs.Stiff.RegularSize.BasisJets
import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
import SigmaModel.Proofs.Compact.Quartic.Quadratic
public import SigmaModel.Proofs.Stiff.RegularSize.WallSetup
public import SigmaModel.Proofs.Stiff.RegularSize.ReferenceJets
import SigmaModel.Proofs.Stiff.RegularFreeEnergy.Limit

/-! # From the potential budgets to the wall free energy (P2:L2625–2666) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff MeasureTheory
open scoped NNReal

/-- The first derivative of the free energy consists of the bare mean alone. -/
theorem first_free_energy_response {κ : Type} [Fintype κ] [DecidableEq κ]
    {g : Grid} {d : ℕ} {γ b : ℝ} (hb : 0 < b)
    {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords g.X d → ℝ}
    (hf : EuclidFamily U W γ) {θ : κ → ℝ} (hθ : θ ∈ U) (label : Fin 1 → κ) :
    euclidParamPartial (fun u => euclidFreeEnergy b (W u)) (List.ofFn label) θ =
      ∫ z, euclidJet W (List.ofFn label) [] θ z ∂euclidLaw b (W θ) := by
  rw [List.ofFn_succ, List.ofFn_zero]
  exact (EuclidLogDerivative.proof d γ b U W hb hf).2 θ hθ (label 0)

/-- Add the edged response to a bound on the centred bare mean. -/
theorem wall_basis_bound {g : Grid} {d k L : ℕ} (hk : 1 ≤ k) (hk₈ : k ≤ 8)
    (hg : g.Legal) (hL : g.L = L) {γ a B η rate : ℝ}
    (hγ : 0 < γ) (ha : 0 < a) (hB : 0 ≤ B) (hη : 0 < η)
    (hrate : rate ≤ min η (min a (Real.sqrt (γ/(2*(B+1))))) / 32)
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) (N : ℕ)
    {U : Set (g.Y × Fin (d+1) → ℝ)} (hV : fieldCoord V ∈ U)
    (hb : 0 < D.b) (hf : EuclidFamily U (D.ambientFamily V E (some N)) (γ/(L : ℝ)^2))
    (hRange : ConditionalRange a B (D.ambientFamily V E (some N) (fieldCoord V)))
    (hpartial : ∀ label : Fin k → g.Y × Fin (d+1),
      euclidParamPartial (fun θ => euclidFreeEnergy D.b (D.ambientFamily V E (some N) θ))
          (List.ofFn label) (fieldCoord V) =
        jet (D.logIntegral V E (some N)) V (fun i => (label i).1)
          (fun i => EuclideanSpace.single (label i).2 1))
    (sizes : ℕ → ℕ → ℝ) (hs : ∀ j k, 0 ≤ sizes j k)
    (R S ε : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (hε : 0 ≤ ε)
    (hRb : ∀ j l, 2 ≤ j+l → j+l ≤ k → sizes j l ≤ R)
    (hSb : ∀ j l, 4 < k → 2 ≤ j+l → j+l < k → sizes j l ≤ S)
    (hεb : ∀ j, 1 ≤ j → j ≤ 2 → sizes j 1 ≤ ε)
    (hjet : let _ := CompactMinimumTools.siteMetric g.coarse
      EuclidJetBound D.b (D.ambientFamily V E (some N)) (fieldCoord V) k (2*(k : ℝ≥0))
        (fun J C => sizes J.length C.length *
          Real.exp (-η * euclidDiameter (J.map Prod.fst ++ C.map g.index))))
    (label : Fin k → g.Y × Fin (d+1)) (S₀ A₀ : ℝ)
    (hmean : |(∫ z, euclidJet (D.ambientFamily V E (some N)) (List.ofFn label) []
        (fieldCoord V) z ∂euclidLaw D.b (D.ambientFamily V E (some N) (fieldCoord V))) - S₀| ≤
      A₀ * Real.exp (-rate * diameter (Prod.fst ∘ label))) :
    let r := min η (min a (Real.sqrt (γ/(2*(B+1)))))
    let Q := 1 + ((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (r/32)
    let P := (d : ℝ)^2 * (2/(γ/(L : ℝ)^2)) * Real.exp (2*r) * Q^2
    let count (n : ℕ) := (n : ℝ)^(n+k) * P^(n-1)
    |jet (D.logIntegral V E (some N)) V (fun i => (label i).1)
      (fun i => EuclideanSpace.single (label i).2 1) - S₀| ≤
      (A₀ + (∑ n ∈ Finset.Icc 2 (2*k), count n * S^n) +
        (∑ n ∈ Finset.Icc 2 (2*k), count n * R^(n-1)) * ε) *
        Real.exp (-rate * diameter (Prod.fst ∘ label)) := by
  intro r Q P count
  rw [← hpartial]
  have hPn : 0 ≤ P := by dsimp only [P]; positivity
  have hcn (n : ℕ) : 0 ≤ count n := by dsimp only [count]; positivity
  have hSn : 0 ≤ ∑ n ∈ Finset.Icc 2 (2*k), count n * S^n :=
    Finset.sum_nonneg fun n _ => by positivity
  have hRn : 0 ≤ (∑ n ∈ Finset.Icc 2 (2*k), count n * R^(n-1)) * ε := by
    exact mul_nonneg (Finset.sum_nonneg fun n _ => by positivity) hε
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk'
  · rw [first_free_energy_response hb hf hV]
    exact hmean.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  let W := D.ambientFamily V E (some N)
  let θ := fieldCoord V
  let A := fun (J : List (g.Y × Fin (d+1))) (C : List g.X) =>
    let _ := CompactMinimumTools.siteMetric g.coarse
    sizes J.length C.length * Real.exp (-η * euclidDiameter (J.map Prod.fst ++ C.map g.index))
  have h := graph_free_energy_response (d := d) (L := L) hk' hk₈ hγ ha hB hη
    g hg hL Prod.fst hb hf θ hV hRange label A sizes R S ε hjet hs (fun _ _ _ _ => le_rfl)
    hRb hSb hεb hR hS hε
  let bare := ∫ z, euclidJet W (List.ofFn label) [] θ z ∂euclidLaw D.b (W θ)
  let total := euclidParamPartial (fun u => euclidFreeEnergy D.b (W u)) (List.ofFn label) θ
  let extra := (∑ n ∈ Finset.Icc 2 (2*k), count n * S^n) +
    (∑ n ∈ Finset.Icc 2 (2*k), count n * R^(n-1)) * ε
  have h₁ : |total-bare| ≤ extra * Real.exp (-(r/32) * diameter (Prod.fst ∘ label)) := h
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Nat.cast_nonneg _))) (add_nonneg hSn hRn))
  change |total-S₀| ≤ _
  calc
    _ = |(total-bare) + (bare-S₀)| := by rw [sub_add_sub_cancel]
    _ ≤ |total-bare| + |bare-S₀| := abs_add_le _ _
    _ ≤ _ := (add_le_add h₁' hmean).trans_eq (by dsimp only [extra]; ring)

private theorem conditionalJet_cast_length {g : Grid} {d k l : ℕ} (h : l = k)
    (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ) (V : Config g.Y (d+1))
    (z : EuclidCoords g.X d) (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1)) :
    conditionalJet F V z (fun i => I (Fin.cast h i)) (fun i => v (Fin.cast h i)) =
      conditionalJet F V z I v := by
  subst l
  rfl

/-- The bare mean is the expectation of the pure potential jet with the
reference energy, incoming remainder and wall terms added separately. -/
theorem bare_mean_bound {g : Grid} {d k : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (N : ℕ) (hk : 1 ≤ k) (hk₈ : k ≤ 8)
    {γ r R η T S r₀ η₀ C₀ Q₀ A A₀ rate : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (_hA₀ : 0 ≤ A₀)
    (hη : rate ≤ η) (hr₀ : rate ≤ r₀) (hηr : η ≤ r₀) (hτn : 0 ≤ D.tests.τ)
    (hE : Stiff.IsFrame (D.pred V) E) (hwall : WallField D V E N γ r R η T S)
    (href : ReferenceJets D V E r₀ η₀ C₀ Q₀)
    (hw : ∀ z, ContDiffAt ℝ (↑(⊤ : ENat))
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.family V E none V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z))
    (label : Fin k → g.Y × Fin (d+1)) (S₀ : ℝ)
    (hS₀ : |S₀| ≤ A₀ * Real.exp (-rate * diameter (Prod.fst ∘ label)))
    (hin : ∀ z, |conditionalJet (D.spinLift V E
        (fun r => remainder D.incoming.K D.incoming.U r.1)) V z
        (Sum.inr ∘ Prod.fst ∘ label) (fun i => (0, EuclideanSpace.single (label i).2 1))| ≤
      A * Real.exp (-rate * diameter (Prod.fst ∘ label))) :
    |(∫ z, euclidJet (D.ambientFamily V E (some N)) (List.ofFn label) []
      (fieldCoord V) z ∂euclidLaw D.b (D.ambientFamily V E (some N) (fieldCoord V))) - S₀| ≤
      (2 * C₀ * (1+S) + A + A₀ + D.tests.τ) * Real.exp (-rate * diameter (Prod.fst ∘ label)) := by
  let I : Fin k → g.X ⊕ g.Y := Sum.inr ∘ Prod.fst ∘ label
  let v (i : Fin k) : Amb d × Amb (d+1) := (0, EuclideanSpace.single (label i).2 1)
  let μ := euclidLaw D.b (D.WM V E N)
  let _ : IsProbabilityMeasure μ := hwall.probability
  have heq : D.ambientFamily V E (some N) (fieldCoord V) = D.WM V E N :=
    (RegularFreeEnergy.ambientFamily_fieldCoord D V V E (some N)).trans
      (RegularFreeEnergy.family_some_self D hE N)
  rw [heq]
  let ex := Real.exp (-rate * diameter (Prod.fst ∘ label))
  have hv (i) : ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1 := by simp [v]
  have hI : blockLabel g ∘ I = Prod.fst ∘ label := rfl
  have he (s : ℝ) (hs : rate ≤ s) :
      Real.exp (-s * diameter (blockLabel g ∘ I)) ≤ ex := by
    rw [hI]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (Nat.cast_nonneg _))
  let fRef := fun z => conditionalJet ((withQuadratic D).family V E none) V z I v
  let fIn := fun z => conditionalJet
    (D.spinLift V E (fun r => remainder D.incoming.K D.incoming.U r.1)) V z I v
  let fWall := fun z => conditionalJet (fun V' => D.J V' (D.localFrame V E V') N) V z I v
  let i₀ : Fin k := ⟨0, by omega⟩
  have hfRef : MemLp fRef 16 μ ∧ euclidLp μ 16 fRef ≤ 2*C₀*(1+S)*ex := by
    have hcut := hwall.moments.cutoff k hk₈ I
    have hsite := hwall.moments.weight r₀ hηr (blockLabel g (I i₀))
    obtain ⟨hmem, hbd⟩ := moment_of_cutoff_envelope (p := 16) I (blockLabel g (I i₀))
      (conditionalJet_continuous _ V I v href.smooth).aestronglyMeasurable hC₀
      (Real.exp_nonneg (-r₀ * diameter (blockLabel g ∘ I)))
      (by norm_num at hcut ⊢; exact hcut) (by norm_num at hsite ⊢; exact hsite)
      (fun z => href.regular z k hk hk₈ I v hv i₀)
    have hS : 0 ≤ 1+S := by
      exact ENNReal.toReal_nonneg.trans hsite.2
    exact ⟨by simpa using hmem, hbd.trans (mul_le_mul_of_nonneg_left (he r₀ hr₀) (by positivity))⟩
  have hfIn : MemLp fIn 16 μ ∧ euclidLp μ 16 fIn ≤ A*ex := by
    have hs (z : EuclidCoords g.X d) : ContDiffAt ℝ (↑(⊤ : ENat))
        (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
          normalizedExtension
            (fun V' => D.spinLift V E (fun r => remainder D.incoming.K D.incoming.U r.1) V' p.2)
            p.1) (fun y => (V y : Amb (d+1)), z) := by
      have hfun : D.spinLift V E (fun r => remainder D.incoming.K D.incoming.U r.1) =
          D.family V E none - (withQuadratic D).family V E none := by
        funext V' z
        exact (family_sub_quadratic D V E V' z).symm
      rw [hfun, family_ambient_sub]
      exact (hw z).sub (href.smooth z)
    have hf := (conditionalJet_continuous _ V I v hs).aestronglyMeasurable (μ := μ)
    have hb (z) : ‖fIn z‖ ≤ A*ex := by rw [Real.norm_eq_abs]; exact hin z
    have hmem : MemLp (fun _ : EuclidCoords g.X d => A*ex) 16 μ := memLp_const _
    refine ⟨hmem.mono' hf (ae_of_all _ hb), ?_⟩
    refine (ENNReal.toReal_mono hmem.eLpNorm_ne_top (eLpNorm_mono_real hf hb)).trans_eq ?_
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, toReal_enorm, Real.norm_of_nonneg (by dsimp [ex]; positivity)]
  obtain ⟨hfm, hfb⟩ := hwall.penalty k hk hk₈ I v hv
  have hfWall : euclidLp μ 16 fWall ≤ D.tests.τ * ex :=
    hfb.trans (mul_le_mul_of_nonneg_left (he η hη) hτn)
  have fEq : euclidJet (D.ambientFamily V E (some N)) (List.ofFn label) [] (fieldCoord V) =
      fun z => fRef z + fIn z + fWall z := by
    funext z
    obtain ⟨U, hU, hFam⟩ := hwall.family
    have hsw := (ambient_family_smooth D V E (some N) hU hFam z).of_le
      (show (k : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) by simp)
    have hs := (hw z).of_le
      (show (k : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) by simp)
    have hsRef := (href.smooth z).of_le
      (show (k : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) by simp)
    have hm := hwall.mixed (List.ofFn label) [] z
    have heq : mixedLabels (List.ofFn label) [] =
        List.ofFn (fun i : Fin k => (I i, v i)) := by simp [mixedLabels, I, v, Function.comp_def]
    rw [heq] at hm
    have hbase : euclidJet (D.ambientFamily V E (some N)) (List.ofFn label) [] (fieldCoord V) z =
        conditionalJet (D.family V E (some N)) V z I v := by
      simpa only [List.get_ofFn, conditionalJet_cast_length] using hm
    rw [modified_jet_eq_add D V E N z I v hs hsw, regular_jet_eq_add D V E z I v hs hsRef] at hbase
    exact hbase
  rw [fEq]
  have hm := (hfRef.1.add hfIn.1).add hfm
  have hI' := GaussianFreeEnergy.abs_integral_le_euclidLp (show (1 : ℝ≥0) ≤ 16 by norm_num)
    (by simpa using hm)
  have hadd₁ := GaussianFreeEnergy.euclidLp_add_le' (show (1 : ℝ≥0) ≤ 16 by norm_num)
    (by simpa using hfRef.1) (by simpa using hfIn.1)
  have hadd₂ := GaussianFreeEnergy.euclidLp_add_le' (show (1 : ℝ≥0) ≤ 16 by norm_num)
    (by simpa using hfRef.1.add hfIn.1) (by simpa using hfm)
  refine (abs_sub _ _).trans ?_
  have h := hI'.trans (hadd₂.trans (add_le_add (hadd₁.trans (add_le_add hfRef.2 hfIn.2)) hfWall))
  exact (add_le_add h hS₀).trans_eq (by dsimp only [ex]; ring)

end SigmaModel.RegularSizeEstimate

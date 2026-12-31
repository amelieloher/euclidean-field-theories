module

public import SigmaModel.Proofs.Del.ReverseResidualBias.TransportDifference
public import SigmaModel.Proofs.Del.ReverseResidualBias.ObservationSupport
public import SigmaModel.Proofs.Del.ReverseResidualBias.DensityRatio
public import SigmaModel.Proofs.Del.ReverseResidualBias.AvoidanceFine
public import SigmaModel.Proofs.Del.ReverseResidualBias.CutoffDerivative
public import SigmaModel.Proofs.Del.ReverseResidualBias.DensityProduct
public import SigmaModel.Proofs.Del.ReverseResidualBias.LogGradient

/-!
# Differentiating the local expression of the transported density

P2:L3825–3835. After restriction to the residual support, the empty-atom
formula is a cutoff, an avoidance probability and an exponential of an
energy difference and a log-partition difference.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

variable {g : Grid} [LinearOrder g.TestLabel]

open HistoryLogIncrement (absence)
open HistoryLocalAgreement (meetingWords)

/-- The local transported expression separates the avoidance probability from the
unrestricted partition ratio. -/
theorem target_expression_eq {D : ConditionalData g 2}
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (V V' : Config g.Y 3) (F : Finset g.Y) (S : Config g.X 3)
    (χ : PassProfile (1/2) 1) (v a₀ : ℝ) (T : Config g.X 3 ≃ Config g.X 3)
    (q : Config g.X 3) (hq : q ∈ chart D.tests.τ) (hq₀ : T.symm q ∈ chart D.tests.τ)
    (hZ₀ : 0 < p.Z ∅ (T.symm q,V)) (hZ₁ : 0 < p.Z ∅ (q,V'))
    (hw : Measurable (p.weight ∅ (T.symm q,V))) (hw₀ : ∀ γ, 0 ≤ p.weight ∅ (T.symm q,V) γ) :
    let ψ := DelJointCut p F S χ v
    let A := ψ (T.symm q,Hist.empty)
    let Q := ∫ γ, absence p F γ ∂p.π ∅ (T.symm q,V)
    let E := fun (q : Config g.X 3) (V : Config g.Y 3) => D.incoming.U q + g.Wzero D.φ q V
    let L := a₀ + D.b * (E q V' - E (T.symm q) V) +
      (Real.log (p.Z ∅ (T.symm q,V)) - Real.log (p.Z ∅ (q,V')))
    DelTargetDensity D p V V' F S χ v T a₀ (q,Hist.empty) *
        (p.Z {w | ¬ Disjoint w.sites F} (T.symm q,V) / p.Z ∅ (q,V')) =
      A * Q * Real.exp L / (∫ z, ψ z ∂DelJointDraw D p V) := by
  intro ψ A Q E L
  have hF : {w : p.Word | ¬ Disjoint w.sites F} = meetingWords p F := by
    ext w
    simp only [meetingWords, Set.mem_ofPred_eq, Finset.disjoint_iff_inter_eq_empty,
      Finset.nonempty_iff_ne_empty]
  have hQ : Q = p.Z (meetingWords p F) (T.symm q,V) / p.Z ∅ (T.symm q,V) := by
    unfold Q
    rw [HistoryLogIncrement.absence_eq_div p ∅ _ F hw hw₀ hZ₀, Set.empty_union]
  have hΔ : DelTransportIncrement D p V V' T (T.symm q,Hist.empty) = E q V' - E (T.symm q) V := by
    unfold DelTransportIncrement
    dsimp only
    rw [empty_undo p, Equiv.apply_symm_apply, ite_eq_left ⟨hq₀,hq⟩]
    unfold E
    ring
  rw [hF, hQ]
  unfold DelTargetDensity L
  dsimp only
  rw [hΔ, Real.exp_add (a₀ + D.b * _) (_ - _), Real.exp_sub,
    Real.exp_log hZ₀, Real.exp_log hZ₁]
  have hh : (p.Z (meetingWords p F) (T.symm q,V) / p.Z ∅ (T.symm q,V)) *
      (p.Z ∅ (T.symm q,V) / p.Z ∅ (q,V')) =
      p.Z (meetingWords p F) (T.symm q,V) / p.Z ∅ (q,V') := by
    field_simp [hZ₀.ne', hZ₁.ne']
  change A * _ / (∫ z, ψ z ∂DelJointDraw D p V) * _ = _
  rw [← hh]
  ring

/-- The target derivative on the common chart follows from bounds on the two
differences in the logarithm and on the source avoidance probability. -/
theorem target_jet_on_support {D : ConditionalData g 2}
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (V : Config g.Y 3) (F : Finset g.Y) (S : Config g.X 3)
    (χ : PassProfile (1/2) 1) {v : ℝ} (hv : 0 < v)
    (T : Config g.X 3 ≃ Config g.X 3) (O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3)
    (hT : ∀ q x, T.symm q x = rotSpin (O x) (q x))
    (J : Config g.X 3 → ℝ)
    (G : (g.X → Amb 3) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hJ : ∀ q, J q = DelJointCut p F S χ v (T.symm q,Hist.empty) * G (Bg.ambientConfig q))
    (q : Config g.X 3) (x : g.X) (w : Amb 3) (hw : ‖w‖ ≤ 1)
    {ρ Bcut Bprob Beng Blog Bamp : ℝ} (ha : 0 ≤ ρ) (hb : 1 ≤ D.b)
    (hC : 0 ≤ Bcut) (hP : 0 ≤ Bprob) (hE : 0 ≤ Beng) (hL : 0 ≤ Blog)
    (hB : 0 ≤ Bamp) (o : g.Y) (radius : ℕ) (hF : ∀ y ∈ F, siteDist o y ≤ radius)
    (hcut : ∀ v' : Amb 3, ‖v'‖ ≤ 1 →
      |jet (fun s => DelJointCut p F S χ v (s,Hist.empty)) (T.symm q) ![x] ![v']| ≤
        if g.index x ∈ F then Bcut else 0)
    (P E H : Config g.X 3 → ℝ) (a₀ : ℝ)
    (hZ : 1 / 2 ≤ ∫ z, DelJointCut p F S χ v z ∂DelJointDraw D p V)
    (hpos : 0 < DelJointCut p F S χ v (T.symm q,Hist.empty) →
      (let L := fun z => a₀ + D.b * E z - H z
       let Z := ∫ z, DelJointCut p F S χ v z ∂DelJointDraw D p V
       (normalizedExtension J =ᶠ[𝓝 (Bg.ambientConfig q)] fun u =>
          normalizedExtension (fun z => DelJointCut p F S χ v (T.symm z,Hist.empty)) u *
          normalizedExtension P u * Real.exp (normalizedExtension L u) / Z) ∧
        Real.exp (L q) / Z ≤ Bamp) ∧
      |P q| ≤ 1 ∧ DifferentiableAt ℝ (normalizedExtension P) (Bg.ambientConfig q) ∧
      DifferentiableAt ℝ (normalizedExtension E) (Bg.ambientConfig q) ∧
      DifferentiableAt ℝ (normalizedExtension H) (Bg.ambientConfig q) ∧
      |jet P q ![x] ![w]| ≤ Bprob * Real.exp (-ρ * siteDist o (g.index x)) ∧
      |jet E q ![x] ![w]| ≤ Beng * Real.exp (-ρ * siteDist o (g.index x)) ∧
      |jet H q ![x] ![w]| ≤ Blog * Real.exp (-ρ * siteDist o (g.index x))) :
    |jet J q ![x] ![w]| ≤
      D.b * (Bamp * (Bcut * Real.exp (ρ * radius) + Bprob + Beng + Blog)) *
        Real.exp (-ρ * siteDist o (g.index x)) := by
  let A (z : Config g.X 3) := DelJointCut p F S χ v (T.symm z,Hist.empty)
  let Q (z : Config g.X 3) := DelJointCut p F S χ v (z,Hist.empty)
  let L (z : Config g.X 3) := a₀ + D.b * E z - H z
  have hA (z : Config g.X 3) : 0 ≤ A z ∧ A z ≤ 1 := by
    unfold A DelJointCut
    split
    · exact ⟨Finset.prod_nonneg (fun _ _ => (χ.bounds _).1),
        Finset.prod_le_one₀ (fun _ _ => (χ.bounds _).1) (fun _ _ => (χ.bounds _).2)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hQs := smooth_empty_cut p F S χ hv
  have hA' := smooth_pullback hQs T.symm O hT
  have hdiff {f : Config g.X 3 → ℝ}
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart Set.univ))
      (r : Config g.X 3) : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig r) :=
    (hf.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _ isOpen_univ).mem_nhds
      (CompactLocalCentres.ambientChart_coe _ r trivial))).differentiableAt (by simp)
  have hdA : DifferentiableAt ℝ (normalizedExtension A) (Bg.ambientConfig q) :=
    hdiff (f := A) (by
      rw [Set.preimage_univ] at hA'
      exact hA') q
  have hdQ : DifferentiableAt ℝ (normalizedExtension Q) (Bg.ambientConfig (T.symm q)) :=
    hdiff hQs _
  have hb' : 0 ≤ D.b := zero_le_one.trans hb
  refine local_density_jet_bound J A P L q x w _ (lt_of_lt_of_le (by norm_num) hZ)
    (fun z => (hA z).1) (hA q).2 hdA G hG hJ (by positivity) (K := Bamp) ?_
  intro hAq
  obtain ⟨⟨he, hamp⟩, hp, hdP, hdE, hdH, hjetP, hjetE, hjetH⟩ := hpos hAq
  obtain ⟨hdL, hjetL⟩ := affine_difference_jet E H q x w a₀ D.b hb' hdE hdH
  refine ⟨he, hdP, hdL, hp, hamp, ?_⟩
  have hjetA : |jet A q ![x] ![w]| ≤ Bcut * Real.exp (ρ * radius) *
      Real.exp (-ρ * siteDist o (g.index x)) := by
    change |jet (Q ∘ T.symm) q ![x] ![w]| ≤ _
    rw [sitewise_first_jet T.symm O hT q hdQ]
    refine (hcut (O x w) (by simpa using hw)).trans ?_
    by_cases hx : g.index x ∈ F
    · have hh : (siteDist o (g.index x) : ℝ) ≤ radius := by exact_mod_cast hF _ hx
      rw [ite_eq_left hx, mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hC (Real.one_le_exp
        (by linarith [mul_le_mul_of_nonneg_left hh ha]))
    · rw [ite_eq_right hx]
      positivity
  have hh := add_le_add (add_le_add hjetA hjetP)
    (hjetL.trans (add_le_add (mul_le_mul_of_nonneg_left hjetE hb') hjetH))
  refine (mul_le_mul_of_nonneg_left hh hB).trans ?_
  let r := Real.exp (-ρ * siteDist o (g.index x))
  change Bamp * (Bcut * Real.exp (ρ * radius) * r + Bprob * r +
      (D.b * (Beng * r) + Blog * r)) ≤ _
  have h₁ := le_mul_of_one_le_left (show 0 ≤ Bcut * Real.exp (ρ * radius) * r by positivity) hb
  have h₂ := le_mul_of_one_le_left (show 0 ≤ Bprob * r by positivity) hb
  have h₃ := le_mul_of_one_le_left (show 0 ≤ Blog * r by positivity) hb
  have hh' := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h₁ h₂) (add_le_add (le_refl (D.b * (Beng * r))) h₃)) hB
  exact hh'.trans_eq (by dsimp only [r]; ring)

end SigmaModel.DelReverseResidualBias

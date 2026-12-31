module

public import SigmaModel.Defs.Compact.Moves
public import SigmaModel.Defs.Moves.Rules
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Moves.SelectorNormal.Jets

/-!
# Jet bounds of the normalised weights on spin configurations (P2:L1756–1760)

The quotient `(1 - P) f / M(μ)` and its complement to one, with `P` the prescribed pass, `f` a
weight and `μ` the mass. Smoothness, jet bounds, and continuity of the jets in a parameter which
enters through `P`.
-/

public section

open Set SigmaModel.Compact

namespace SigmaModel.CompactSelectorNormalization

variable {X : Type*} [Fintype X] {n : ℕ}

omit [Fintype X] in
private theorem ext_apply (F : Config X n → ℝ) {v : X → Amb n}
    (hv : v ∈ ambientChart (univ : Set (Config X n))) :
    normalizedExtension F v = F (fun x => unitSpin (v x) (hv.1 x)) :=
  dite_eq_left hv.1

private theorem isOpen_univChart : IsOpen (ambientChart (univ : Set (Config X n))) :=
  CompactLocalCentres.isOpen_ambientChart univ isOpen_univ

omit [Fintype X] in
private theorem coe_mem (q : Config X n) :
    (fun x => (q x : Amb n)) ∈ ambientChart (univ : Set (Config X n)) :=
  CompactLocalCentres.ambientChart_coe univ q trivial

/-- `smoothBound` may be read on any function which agrees with the extension on the chart. -/
private theorem smoothBound_of_eqOn {F : Config X n → ℝ} {G : (X → Amb n) → ℝ} {m : ℕ} {B : ℝ}
    (he : EqOn (normalizedExtension F) G (ambientChart (univ : Set (Config X n))))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (ambientChart (univ : Set (Config X n))))
    (hB : ∀ q : Config X n, ∀ k ≤ m, ‖iteratedFDeriv ℝ k G (fun x => (q x : Amb n))‖ ≤ B) :
    smoothBound F m B := by
  refine ⟨hG.congr he, fun q k hk => ?_⟩
  have h := (he.eventuallyEq_of_mem (isOpen_univChart.mem_nhds (coe_mem q))).iteratedFDeriv ℝ k
  rw [h.eq_of_nhds]
  exact hB q k hk

/-- The complement to one. -/
theorem smoothBound_one_sub {F : Config X n → ℝ} {m : ℕ} {B : ℝ} (hF : smoothBound F m B) :
    smoothBound (fun q => 1 - F q) m (1 + B) := by
  refine smoothBound_of_eqOn (G := fun v => 1 - normalizedExtension F v) (fun v hv => ?_)
    (contDiffOn_const.sub hF.1) fun q => ?_
  · simp only [ext_apply _ hv]
  have h0 := hF.2 q 0 (Nat.zero_le m)
  rw [norm_iteratedFDeriv_zero] at h0
  refine jet_const_sub_le isOpen_univChart (coe_mem q) hF.1 ?_ fun i hi =>
    (hF.2 q i hi).trans (le_add_of_nonneg_left zero_le_one)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  exact add_le_add le_rfl h0

omit [Fintype X] in
/-- The extension of the quotient, written with the extensions of its three data. -/
private theorem eqOn_quot (P f μ : Config X n → ℝ) (M : ℝ → ℝ) :
    EqOn (normalizedExtension fun q => (1 - P q) * f q / M (μ q))
      (fun v => (1 - normalizedExtension P v) *
        (normalizedExtension f v * (M (normalizedExtension μ v))⁻¹))
      (ambientChart (univ : Set (Config X n))) := fun v hv => by
  simp only [ext_apply _ hv]
  rw [div_eq_mul_inv, mul_assoc]

/-- The jet bound of `(1 - P) f / M(μ)`, of degree `m + 2` in the bound of the data. -/
theorem smoothBound_quot {P f μ : Config X n → ℝ} {M : ℝ → ℝ} {m : ℕ} {A K : ℝ}
    (hA : 1 ≤ A) (hP : smoothBound P m A) (hf : smoothBound f m A) (hμ : smoothBound μ m A)
    (hP01 : ∀ q, 0 ≤ P q ∧ P q ≤ 1)
    (hR : ContDiff ℝ (⊤ : ℕ∞) fun t => (M t)⁻¹)
    (hK : ∀ q, ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun t => (M t)⁻¹) (μ q)‖ ≤ K) :
    smoothBound (fun q => (1 - P q) * f q / M (μ q)) m
      (2 ^ m * A * (2 ^ m * A * (m.factorial * K * A ^ m))) := by
  have hU : IsOpen (ambientChart (univ : Set (Config X n))) := isOpen_univChart
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (M (normalizedExtension μ v))⁻¹)
      (ambientChart (univ : Set (Config X n))) := hR.comp_contDiffOn hμ.1
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => 1 - normalizedExtension P v)
      (ambientChart (univ : Set (Config X n))) := contDiffOn_const.sub hP.1
  refine smoothBound_of_eqOn (eqOn_quot P f μ M) (h1.mul (hf.1.mul hr)) fun q => ?_
  have hx := coe_mem q
  have hμx : normalizedExtension μ (fun x => (q x : Amb n)) = μ q :=
    CompactLocalCentres.normalizedExtension_coe μ q
  have hPx : normalizedExtension P (fun x => (q x : Amb n)) = P q :=
    CompactLocalCentres.normalizedExtension_coe P q
  have hrjet : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun v => (M (normalizedExtension μ v))⁻¹)
      (fun x => (q x : Amb n))‖ ≤ m.factorial * K * A ^ m :=
    jet_comp_le (R := fun t => (M t)⁻¹) hU hx hμ.1 hR hA (hμ.2 q)
      (fun i hi => by simpa only [hμx] using hK q i hi)
  have h1jet : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun v => 1 - normalizedExtension P v)
      (fun x => (q x : Amb n))‖ ≤ A := by
    refine jet_const_sub_le hU hx hP.1 ?_ (hP.2 q)
    rw [hPx, Real.norm_of_nonneg (sub_nonneg.mpr (hP01 q).2)]
    exact (sub_le_self _ (hP01 q).1).trans hA
  exact jet_mul_le hU hx h1 (hf.1.mul hr) h1jet (jet_mul_le hU hx hf.1 hr (hf.2 q) hrjet)

/-- Continuity in the parameter of the jets of the quotient. -/
theorem continuousOn_jet_quot {P : ℝ → Config X n → ℝ} {f μ : Config X n → ℝ} {M : ℝ → ℝ}
    {s : Set ℝ}
    (hP : ∀ θ ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (P θ))
      (ambientChart (univ : Set (Config X n))))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f)
      (ambientChart (univ : Set (Config X n))))
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension μ)
      (ambientChart (univ : Set (Config X n))))
    (hR : ContDiff ℝ (⊤ : ℕ∞) fun t => (M t)⁻¹) (q : Config X n)
    (hc : ∀ i : ℕ, ContinuousOn (fun θ =>
      iteratedFDeriv ℝ i (normalizedExtension (P θ)) (fun x => (q x : Amb n))) s) (k : ℕ) :
    ContinuousOn (fun θ => iteratedFDeriv ℝ k
      (normalizedExtension fun q => (1 - P θ q) * f q / M (μ q))
      (fun x => (q x : Amb n))) s := by
  have hU : IsOpen (ambientChart (univ : Set (Config X n))) := isOpen_univChart
  have hx := coe_mem q
  set h : (X → Amb n) → ℝ := fun v =>
    normalizedExtension f v * (M (normalizedExtension μ v))⁻¹ with hh
  have hhs : ContDiffOn ℝ (⊤ : ℕ∞) h (ambientChart (univ : Set (Config X n))) :=
    hf.mul (hR.comp_contDiffOn hμ)
  have he : EqOn (fun θ => iteratedFDeriv ℝ k
        (normalizedExtension fun q => (1 - P θ q) * f q / M (μ q)) (fun x => (q x : Amb n)))
      (fun θ => iteratedFDeriv ℝ k h (fun x => (q x : Amb n)) -
        iteratedFDeriv ℝ k (fun v => normalizedExtension (P θ) v * h v)
          (fun x => (q x : Amb n))) s := by
    intro θ hθ
    have h1 : ContDiffAt ℝ k h (fun x => (q x : Amb n)) :=
      (hhs.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffAt ℝ k (fun v => normalizedExtension (P θ) v * h v)
        (fun x => (q x : Amb n)) :=
      (((hP θ hθ).mul hhs).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have hev := ((eqOn_quot (P θ) f μ M).eventuallyEq_of_mem (hU.mem_nhds hx)).iteratedFDeriv
      ℝ k
    dsimp only
    rw [hev.eq_of_nhds, ← iteratedFDeriv_sub_apply h1 h2]
    congr 2
    funext v
    simp only [Pi.sub_apply, hh]
    ring
  exact (continuousOn_const.sub
    (continuousOn_jet_mul (p := fun θ => normalizedExtension (P θ)) hU hx hP hhs hc k)).congr he

/-- Continuity in the parameter of the jets of a complement to one. -/
theorem continuousOn_jet_one_sub {F : ℝ → Config X n → ℝ} {s : Set ℝ}
    (hF : ∀ θ ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (F θ))
      (ambientChart (univ : Set (Config X n))))
    (q : Config X n) (k : ℕ)
    (hc : ContinuousOn (fun θ =>
      iteratedFDeriv ℝ k (normalizedExtension (F θ)) (fun x => (q x : Amb n))) s) :
    ContinuousOn (fun θ => iteratedFDeriv ℝ k (normalizedExtension fun q => 1 - F θ q)
      (fun x => (q x : Amb n))) s := by
  have hU : IsOpen (ambientChart (univ : Set (Config X n))) := isOpen_univChart
  have hx := coe_mem q
  have he : EqOn (fun θ => iteratedFDeriv ℝ k (normalizedExtension fun q => 1 - F θ q)
        (fun x => (q x : Amb n)))
      (fun θ => iteratedFDeriv ℝ k (fun _ : X → Amb n => (1 : ℝ)) (fun x => (q x : Amb n)) -
        iteratedFDeriv ℝ k (normalizedExtension (F θ)) (fun x => (q x : Amb n))) s := by
    intro θ hθ
    have h2 : ContDiffAt ℝ k (normalizedExtension (F θ)) (fun x => (q x : Amb n)) :=
      ((hF θ hθ).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have he1 : EqOn (normalizedExtension fun q => 1 - F θ q)
        ((fun _ => (1 : ℝ)) - normalizedExtension (F θ))
        (ambientChart (univ : Set (Config X n))) := fun v hv => by
      simp only [Pi.sub_apply, ext_apply _ hv]
    have hev := (he1.eventuallyEq_of_mem (hU.mem_nhds hx)).iteratedFDeriv ℝ k
    dsimp only
    rw [hev.eq_of_nhds, iteratedFDeriv_sub_apply contDiffAt_const h2]
  exact (continuousOn_const.sub hc).congr he

end SigmaModel.CompactSelectorNormalization

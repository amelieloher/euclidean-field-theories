module

public import SigmaModel.Proofs.Loc.Near.Polynomials
public import SigmaModel.Proofs.Loc.Near.ExponentParts
public import SigmaModel.Proofs.Loc.Near.WordAlgebra
import Mathlib.Tactic.Linarith

/-! Full and discarded polygon derivatives for `LocDerivativeNear` (L3002 and L3008). -/

public section

namespace SigmaModel.LocNear

open Classical in
theorem poly_word_control (n k : ℕ) (hk : 1 ≤ k) (σ : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ polyOrders, 0 < σ p.1 p.2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀
      {G : Type} [Fintype G] [AddCommGroup G] (T : Periods G)
      (a : PolyCoef) (C_L : ℝ) (_ha : CoefBound a σ C_L)
      (b : ℝ) (_hb : 1 ≤ b) (sym : Finset (Bool × Bool × Bool))
      (keep : (p : ℕ × ℕ) → G → (Fin p.2 → Site 0 0 × Site 0 0) → Prop)
      (R : ℝ) (_hR : 0 ≤ R) (_hkeep : ∀ p ∈ polyOrders, ∀ o d, keep p o d → R ≤ polyLength d)
      (S : Finset G) (q : Config G n) (w : LocWord G n),
      w.length = k → w.IsUnit → (∀ d ∈ w, d.1 ∈ S) → S.card ≤ k →
      let P := polynomialPart (n := n) T a b sym keep
      ContDiff ℝ w.length (fun t => P (locSpinFlow w t q)) ∧
        |locWordDeriv w P q| ≤ C * C_L * b * Real.exp (-c * R) := by
  obtain ⟨C, c, hC, hc, h⟩ := polynomial_local n k σ hs
  obtain ⟨D, hD, hword⟩ := Bg.RotWordAmbient.proof k hk
  refine ⟨D * C * k * 18 ^ k, c, by positivity, hc, ?_⟩
  intro G _ _ T a CL ha b hb sym keep R hR hkeep S q w hl hw hS hcap P
  obtain ⟨f, t, hf, he, hj⟩ := h T a CL ha b hb sym keep R hR hkeep S q
  have hfw : ContDiff ℝ w.length f := by rwa [hl]
  have hl' : 1 ≤ w.length := by rwa [hl]
  have he' (t' : Fin w.length → ℝ) :
      P (locSpinFlow w t' q) = f (Bg.ambientConfig (locSpinFlow w t' q)) + t :=
    he _ (fun x hx => flow_fixed_outside w q hw S hS t' x hx)
  have hCL : 0 ≤ CL := by simpa using (ha (1, 2) (by simp [polyOrders])).2 ∅
  refine ⟨?_, ?_⟩
  · simp only [he', spin_flow_ambient w hw]
    exact (hfw.comp ((smooth_ambient_flow w w.length).comp
      (contDiff_id.prodMk contDiff_const))).add contDiff_const
  · rw [word_eq_of_ambient_agreement w q hw hl' S hS P f t hfw he, ← Real.norm_eq_abs]
    let N := C * S.card * CL * Real.exp (-c * R) * 18 ^ k * b
    have hn : 0 ≤ N := by dsimp [N]; positivity
    have hs' (j : ℕ) (_ : 1 ≤ j) (hj' : j ≤ k) :
        ‖iteratedFDeriv ℝ j f (Bg.ambientConfig q)‖ ≤ N := by
      refine (hj _ j hj').trans ?_
      dsimp [N]
      gcongr
      norm_num
    have h' := hword n f q N hf.contDiffAt hs' w hl (fun d hd => (hw d hd).2)
    refine h'.trans ?_
    dsimp only [N]
    have hcap' : (S.card : ℝ) ≤ k := by exact_mod_cast hcap
    calc
      _ ≤ D * (C * k * CL * Real.exp (-c * R) * 18 ^ k * b) := by gcongr
      _ = _ := by ring

open Classical in
theorem polygon_tail_control (n k : ℕ) (hk : 1 ≤ k) (σ : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ polyOrders, 0 < σ p.1 p.2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] (T : Periods G)
      (K : StepRules) (i : ℕ) (C_L : ℝ) (_ha : CoefBound (K.poly i) σ C_L)
      (b u rad : ℝ) (_hb : 1 ≤ b) (_hrad : 8 ≤ rad) (base q : Config G n)
      (S : Finset G) (w : LocWord G n),
      w.length = k → w.IsUnit → (∀ d ∈ w, d.1 ∈ S) → S.card ≤ k →
      let P := polynomialPart T (K.poly i) b K.sym (polyShort T K u base)
      let P' := polynomialPart T (K.poly i) b K.sym
        (fun p o d => polyShort T K u base p o d ∧ polyWithin T K rad p o d)
      |locWordDeriv w P q| ≤ C * C_L * b ∧
        |locWordDeriv w P' q - locWordDeriv w P q| ≤
          C * C_L * b * Real.exp (-c * rad) := by
  obtain ⟨C, c, hC, hc, h⟩ := poly_word_control n k hk σ hs
  refine ⟨C, c / 8, hC, by positivity, ?_⟩
  intro G _ _ T K i CL ha b u rad hb hrad base q S w hl hw hS hSc P P'
  let Kp := fun (p : ℕ × ℕ) o d => polyShort T K u base p o d
  let d : Config G n → ℝ :=
    polynomialPart T (K.poly i) b K.sym (fun p o d => Kp p o d ∧ ¬ polyWithin T K rad p o d)
  have he (x : Config G n) : P x = P' x + d x :=
    polynomial_partition T ha b K.sym Kp (polyWithin T K rad) x
  obtain ⟨_, h1⟩ := h T (K.poly i) CL ha b hb K.sym Kp 0 le_rfl
    (fun p _ o d _ => by unfold polyLength; positivity) S q w hl hw hS hSc
  obtain ⟨hps, _⟩ := h T (K.poly i) CL ha b hb K.sym
    (fun p o d => Kp p o d ∧ polyWithin T K rad p o d) 0 le_rfl
    (fun p _ o d _ => by unfold polyLength; positivity) S q w hl hw hS hSc
  obtain ⟨hds, h2⟩ := h T (K.poly i) CL ha b hb K.sym
    (fun p o d => Kp p o d ∧ ¬ polyWithin T K rad p o d) (rad / 8) (by positivity)
    (fun _ _ o d hd => large_poly_length d K.sym (toPlane (T.lift o)) hrad hd.2)
    S q w hl hw hS hSc
  have hD : locWordDeriv w P q = locWordDeriv w P' q + locWordDeriv w d q := by
    refine Eq.trans ?_ (word_add w q P' d hps.contDiffAt hds.contDiffAt)
    simp only [locWordDeriv, he]
  refine ⟨by simpa [Kp, P] using h1, ?_⟩
  rw [hD, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg]
  convert h2 using 1
  ring

end SigmaModel.LocNear

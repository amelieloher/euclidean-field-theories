module

public import SigmaModel.Proofs.Count.RawTail.InputRegular
public import SigmaModel.Statements.Exp.Bulk
public import SigmaModel.Proofs.Count.RawKept.Translation

/-! Plane selection translations in the finite-pattern comparison (L7073). -/

public section

namespace SigmaModel.CountRawKept

open Bg.Polymer
open scoped Classical

/-- The translation laws for a fixed step on the plane. -/
structure PlaneTranslation {n : ℕ} (X : StepOn ℂ n Lattice Lattice) : Prop where
  valid : ∀ C a, X.ValidSel (C.image (shiftLabel X.g a)) ↔ X.ValidSel C
  supp : ∀ C a, X.ValidSel C → ∀ l ∈ C,
    X.supp (shiftLabel X.g a l) = (X.supp l).image (· + a)
  anchor : ∀ C a, X.ValidSel C → ∀ l ∈ C, ∀ o,
    X.anchor (shiftLabel X.g a l) (o + a) = X.anchor l o
  weight : ∀ C a, X.ValidSel C → ∀ V,
    X.selections.weight (C.image (shiftLabel X.g a)) V =
      X.selections.weight C (fun Y => V (Y + a))

/-- The plane input is translation covariant by admission, so the weight translation theorem
applies uniformly at the fixed scales. -/
theorem translation_frame (h : WeightTranslation.Stmt) :
    CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P Dlog W Kc C₀ =>
      CountDepthDomain n φ L H C₀ fun j U _U' w _ =>
        ∀ i, 0 < i →
        let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
        ∀ b : ℝ, s.InRange i b → ∀ a : CountRemainder n _,
          a.Admitted U turnCodes s i 8 64 2 w →
          ∀ F : CountTower, F = T ∨ F = V →
            PlaneTranslation ((F.stepData Cl s i b W Kc).onPlane a.bulk) := by
  intro n hn φ hφ Cl hCl
  obtain ⟨m, L₀, P₀, h⟩ := h n Cl hn hCl
  refine ⟨L₀, 1, one_pos, ?_⟩
  intro L hL hL2 hev T V hT hV σ rate C ρ hrate hC hρ hρ' hco hdiff
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ C
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max 3 K, max P₀ 1001, le_max_left _ _, lt_max_of_lt_right (by norm_num), ?_⟩
  intro C' hC' P Dlog hP hDl
  obtain ⟨H₁, h⟩ := h P ((le_max_left _ _).trans hP)
  have hP1 : 1000 < P := by linarith [(le_max_right P₀ 1001).trans hP]
  obtain ⟨H₂, hH₂, hO⟩ := CountRawTail.countStepOver n L hn hL2 φ hφ P Dlog hP1
  refine ⟨max H₁ H₂, hH₂.trans_le (le_max_right _ _), ?_⟩
  intro H hH e v hf
  have hH1 := (le_max_left _ _).trans hH
  have hH2 := (le_max_right _ _).trans hH
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' i hi s b hb a ha F hF
  let X := F.stepData Cl s i b W Kc
  have hsc := hO H hH2 i j hi hj
  have hFr : F.formal.sym = turnCodes ∧ F.formal.grid i = ordinaryGrid φ L ∧
      F.formal.IsRegular Cl F.form (fun i => (F.formal.ops i).cov) F.root ∧
      CoefBound (F.formal.poly i) σ C := by
    rcases hF with rfl | rfl
    · refine ⟨hT.2.2.1, ?_, hT.2.2.2, (hco i).1⟩
      rw [hT.2.1]; cases i with | zero => omega | succ i => rfl
    · refine ⟨hV.2.2.1, ?_, hV.2.2.2, (hco i).2⟩
      rw [hV.2.1]; cases i with | zero => omega | succ i => rfl
  obtain ⟨hsym, hgrid, hreg, hcoef⟩ := hFr
  have hXr : X.IsRegular Cl n L σ C W Kc P H j := by
    have hh := hreg.isRegular_stepData (s := s) (W := W) (Kc := Kc) (i := i) (b := b)
      (by rw [hgrid]; exact .inl rfl) hcoef hb
    rwa [show s.N - i = j by change i + j - i = j; omega] at hh
  have hKw : K * s.M (i + 1) ≤ w' := by
    refine le_trans ?_ hm'
    have he : s.M (i + 1) = stepM n L H (j - 1) := by
      change stepM n L H (i + j - (i + 1)) = _
      congr 1; omega
    rw [he]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC') (Nat.cast_nonneg _)
  have hover := hsc.2.2 b hb X rfl hgrid hsym rfl rfl rfl rfl G G' U U' w w' K hc hl' hww hKw
    8 64 2 (.inr rfl) (by norm_num) (by norm_num) (by norm_num) a ha
  obtain ⟨_, hbulk, _, _, hscale, _⟩ := hover
  have hplane := StepData.isOver_plane hbulk hscale
  have hsympair : IsSymmetricPair X.sym a.bulkSmooth a.bulkCover :=
    ⟨hbulk.regular.translate, hbulk.regular.square⟩
  have hh := h H hH1 j hj X hXr ℂ (X.onPlane a.bulk) 8 _ _ rfl hplane.regular
    rfl rfl hsympair
  exact ⟨fun C a => (hh C a).1, fun C a hC l hl => ((hh C a).2 hC).1 l hl 0 |>.1,
    fun C a hC l hl o => ((hh C a).2 hC).1 l hl o |>.2,
    fun C a hC => ((hh C a).2 hC).2⟩

open Finset

/-- Translation carries the entire support of a valid selection. -/
theorem PlaneTranslation.support {n : ℕ} {X : StepOn ℂ n Lattice Lattice}
    (h : PlaneTranslation X) {C : Finset (StepLabel Lattice Lattice)}
    (hC : X.ValidSel C) (a : Lattice) :
    X.selections.support (C.image (shiftLabel X.g a)) =
      (X.selections.support C).image (· + a) := by
  simp only [Selections.support, supportUnion, StepOn.selections, Finset.image_biUnion,
    Finset.biUnion_image]
  ext x
  simp only [Finset.mem_biUnion]
  exact exists_congr fun l => and_congr_right fun hl => by rw [h.supp C a hC l hl]

/-- Translation carries the whole background jet-test graph. -/
theorem PlaneTranslation.graph {n : ℕ} {X : StepOn ℂ n Lattice Lattice}
    (h : PlaneTranslation X) {C : Finset (StepLabel Lattice Lattice)}
    (hC : X.ValidSel C) (a : Lattice) :
    X.selections.graph X.T' (C.image (shiftLabel X.g a)) =
      (X.selections.graph X.T' C).image (fun e => (e.1 + a, e.2)) := by
  simp only [Selections.graph, StepOn.selections, Finset.image_biUnion, Finset.biUnion_image]
  ext e
  simp only [Finset.mem_biUnion]
  exact exists_congr fun l => and_congr_right fun hl => by
    rw [h.supp C a hC l hl]
    have hh := iff_of_eq (congrArg (fun P => e ∈ P) (bondsIn_translate X.T' (X.supp l) a))
    simpa only [Periods.bondsIn, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      using hh

end SigmaModel.CountRawKept

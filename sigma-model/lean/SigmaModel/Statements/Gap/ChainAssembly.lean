module

public import SigmaModel.Defs.Gap.Last
public import SigmaModel.Defs.Grad.Chain
public import SigmaModel.Statements.Del.Removal
public import SigmaModel.Statements.Gap.SumAssembly

/-!
# Read the finite level sum, P2:L6256–6264, L6292–6328.
These lemmas give the finite-sequence interface for the actual chain readout.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Grad Hist Gap Del

/-- Extend a finite sequence at irrelevant indices by zero. -/
def gapCostSequence {N : ℕ} {X : Type*} [Zero X] (F : Fin N → X) (i : ℕ) : X :=
  if h : i < N then F ⟨i,h⟩ else 0

theorem gapCostSequence_at {N : ℕ} {X : Type*} [Zero X] (F : Fin N → X)
    (i : Fin N) : gapCostSequence F i.val = F i := by
  simp [gapCostSequence,i.isLt]

theorem gapVarianceTelescopes (V : ℕ → ℝ) (J : ℕ) :
    (∑ i ∈ Finset.range J, (V i-V (i+1))) = V 0-V J := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ,ih]; ring

/-- P2:L6262,L6325. This form covers either terminal cost, including J=0. -/
theorem gapChainVarianceSum {s : Schedule} {hs : s.Valid} (D : Chain s hs)
    (t : Tests) (K : ReverseKernels s hs false) (f : Config (s.LevelSite false 0) s.n → ℂ)
    (Vmic E C Q : ℝ)
    (initial : Vmic-levelVar D t K f 0 ≤ C*E/s.β)
    (terminal : levelVar D t K f (Fin.last s.J) ≤ Q) :
    let V := gapCostSequence (levelVar D t K f)
    Vmic ≤ C*E/s.β + (∑ i ∈ Finset.range s.J, (V i-V (i+1))) + Q := by
  dsimp only
  rw [gapVarianceTelescopes]
  have h₀ : gapCostSequence (levelVar D t K f) 0 = levelVar D t K f 0 :=
    gapCostSequence_at _ 0
  have hJ : gapCostSequence (levelVar D t K f) s.J =
      levelVar D t K f (Fin.last s.J) := gapCostSequence_at _ (Fin.last s.J)
  rw [h₀,hJ]
  linarith only [initial,terminal]

/-- Conversion of a finite disk cost into the real recurrence. P2:L6297.
This cannot be applied until the right-hand cost is finite. -/
theorem gapDiskRead (R C : ℝ) (Q : ℝ≥0∞) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hQ : Q ≠ ⊤) (h : ENNReal.ofReal R ≤ ENNReal.ofReal C * Q) :
    R ≤ C*Q.toReal := by
  have hfin : ENNReal.ofReal C * Q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ
  have h' := ENNReal.toReal_mono hfin h
  simpa only [ENNReal.toReal_ofReal hR,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC] using h'

/-- Insertion costs are finite by induction from p.del.insert. P2:L6271,
L6277. The disk finiteness proof is independently GapDiskFiniteness. -/
theorem gapInsertionFinite {J : ℕ} (I : Fin (J+1) → ℝ≥0∞) (a : ℝ≥0∞)
    (hI : I 0 ≠ ⊤) (ha : a ≠ ⊤) (B : Fin J → ℝ)
    (hstep : ∀ i, I i.succ ≤ a*I i.castSucc+ENNReal.ofReal (B i)) :
    ∀ i, I i ≠ ⊤ := by
  intro i
  induction i using Fin.induction with
  | zero => exact hI
  | succ i ih =>
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ha ih,ENNReal.ofReal_ne_top⟩) (hstep i)

/-- P2:L6256–6264 on the actual chain. This applies the regular removal
statement to the projection/initial readout, before passing to the scalar sum.
The readout constants and the removal constant enlarge one uniform B before H. -/
theorem assembleHigherChain
    (sums : GapScaleSums.Stmt) (terminal : GapTerminalScale.Stmt)
    (normalize : GapNormalizeHigher.Stmt) (iterate : GapHigherRecurrence.Stmt)
    (remove : DelRegularRemoval.Stmt)
    (n L : ℕ) (hn : 4 ≤ n) (r : Del.Rules n L) (hr : r.Valid)
    (a : ℝ) (ha : 0 < a)
    (b₁ : ℕ) (hb₁ : 10*r.t.mesh < b₁) (hbr : r.moveRadius ≤ b₁)
    (u c B E' : ℝ) (hu : 0 < u) (huα : u ≤ r.α/32) (hc : 0 < c) (hB : 1 ≤ B) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∀ Cterminal > (0 : ℝ), ∃ C β₀ : ℝ, 0 < C ∧ H ≤ β₀ ∧
      ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta n β ≤ R →
      ∀ hs : (r.schedule H β R).Valid,
      let s := r.schedule H β R
      ∀ D : Chain s hs, r.ChainValid D →
      ∀ K : ReverseKernels s hs false, ReverseIdentities D r.φ r.t K →
      letI := s.levelNeZero hs false 0
      ∀ f : Config (s.LevelSite false 0) n → ℂ,
        Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
        let P := Pcost D r.φ r.t r.Kvel K f
        let R₀ := Rcost D r.φ r.t K f u
        let V := levelVar D r.t K f
        let E := Ecost hs f
        let G := chainProduct D r.φ E'
        ∀ Vmic : ℝ,
        GapScaleControl n L s.J B H β (fun i => D.b (i : ℕ)) G →
        0 ≤ E → P 0 ≤ B*E → Vmic-V 0 ≤ B*E/β →
        (∀ i, 0 ≤ P i) →
        (∀ i : Fin s.J, 0 ≤ R₀ i ∧
          P i.succ ≤ G (i.val+1)/G i.val*P i.castSucc +
            B*Real.exp (-c*D.b i.val)*R₀ i ∧
          V i.castSucc-V i.succ ≤ B*(P i.castSucc/D.b i.val+R₀ i)) →
        V (Fin.last s.J) ≤ Cterminal*P (Fin.last s.J) →
        Vmic ≤ C*tBeta n β*E := by
  obtain ⟨CR,HR,hCR,hHR,hrem⟩ := remove n L r hr b₁ hb₁ hbr u hu huα a ha
  let Bbar := max B CR
  have hBbar : 1 ≤ Bbar := hB.trans (le_max_left _ _)
  have hB' : B ≤ Bbar := le_max_left _ _
  have hCR' : CR ≤ Bbar := le_max_right _ _
  obtain ⟨HS,hHS,hscalar⟩ := assembleGapHigherScalar sums terminal normalize iterate
    n L hn (by have := hr.2.1; omega) Bbar c hBbar hc
  refine ⟨max HR HS,hHR.trans (le_max_left _ _),?_⟩
  intro H hH Cterminal hCt
  have hHR' := (le_max_left HR HS).trans hH
  have hHS' := (le_max_right HR HS).trans hH
  obtain ⟨C,hC,hsum⟩ := hscalar H hHS' Cterminal hCt
  obtain ⟨β₀,hβ₀,hrem⟩ := hrem H hHR'
  refine ⟨C,β₀,hC,hβ₀,?_⟩
  intro β hβ R hR hs
  dsimp only
  intro D hD K hK f hf hsf Vmic hscale hE hP₀ hinit hPn hobs hlast
  let s := r.schedule H β R
  let P := Pcost D r.φ r.t r.Kvel K f
  let R₀ := Rcost D r.φ r.t K f u
  let V := levelVar D r.t K f
  let E := Ecost hs f
  let G := chainProduct D r.φ E'
  let b := fun i : ℕ => D.b (i : ℕ)
  let p := gapCostSequence P
  let rr := gapCostSequence R₀
  let vv := gapCostSequence V
  have hBpos : 0 < B := by linarith
  have hHpos : 0 < H := by linarith [hHR.trans hHR']
  have hβH := hβ₀.trans hβ
  have hscale' := gapScaleControl_mono hBpos hB' hHpos hscale
  have hb : ∀ i ≤ s.J, 0 < b i := fun i hi =>
    hHpos.trans_le (hscale.2.2.2.2.1 i hi).1
  have hp : ∀ i ≤ s.J, 0 ≤ p i := by
    intro i hi
    let j : Fin (s.J+1) := ⟨i,by omega⟩
    change 0 ≤ gapCostSequence P j.val
    rw [gapCostSequence_at]
    exact hPn j
  have hp₀ : p 0 ≤ Bbar*E := by
    change gapCostSequence P (0 : Fin (s.J+1)).val ≤ _
    rw [gapCostSequence_at]
    exact hP₀.trans (mul_le_mul_of_nonneg_right hB' hE)
  have hrr := hrem β R hβ hR hs D hD K hK f hf hsf
  have hrawRem : ∀ i < s.J, rr i ≤ Bbar*p i/b i := by
    intro i hi
    let j : Fin s.J := ⟨i,hi⟩
    change gapCostSequence R₀ j.val ≤ Bbar*gapCostSequence P j.castSucc.val/b i
    rw [gapCostSequence_at,gapCostSequence_at]
    exact ((hrr j).1 hn).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCR' (hPn j.castSucc)) (hb i hi.le).le)
  have hrawProj : ∀ i < s.J,
      p (i+1) ≤ G (i+1)/G i*p i+Bbar*Real.exp (-c*b i)*rr i := by
    intro i hi
    let j : Fin s.J := ⟨i,hi⟩
    change gapCostSequence P j.succ.val ≤
      G (i+1)/G i*gapCostSequence P j.castSucc.val +
        Bbar*Real.exp (-c*b i)*gapCostSequence R₀ j.val
    rw [gapCostSequence_at,gapCostSequence_at,gapCostSequence_at]
    exact (hobs j).2.1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB'
        (Real.exp_pos _).le) (hobs j).1))
  have hrawLoss : ∀ i < s.J, vv i-vv (i+1) ≤ Bbar*(p i/b i+rr i) := by
    intro i hi
    let j : Fin s.J := ⟨i,hi⟩
    change gapCostSequence V j.castSucc.val-gapCostSequence V j.succ.val ≤
      Bbar*(gapCostSequence P j.castSucc.val/b i+gapCostSequence R₀ j.val)
    rw [gapCostSequence_at,gapCostSequence_at,gapCostSequence_at,gapCostSequence_at]
    exact (hobs j).2.2.trans (mul_le_mul_of_nonneg_right hB'
      (add_nonneg (div_nonneg (hPn j.castSucc) (hb i hi.le).le) (hobs j).1))
  have hi : Vmic-V 0 ≤ Bbar*E/β := hinit.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB' hE)
      (hHpos.trans_le hβH).le)
  have hvs := gapChainVarianceSum D r.t K f Vmic E Bbar
    (Cterminal*P (Fin.last s.J)) hi hlast
  have hlast' : p s.J = P (Fin.last s.J) := gapCostSequence_at P (Fin.last s.J)
  rw [← hlast'] at hvs
  exact hsum β hβH s.J b G hscale' E hE p rr (fun i => vv i-vv (i+1)) Vmic
    hp hp₀ hrawProj hrawRem hrawLoss hvs

end SigmaModel

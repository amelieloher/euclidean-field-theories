module

public import SigmaModel.Statements.Stiff.ClockSupply

/-!
# `ChainStep`: the chain with one more stage, P2:L2993–3032

`ChainStep.extend` replaces the energies, kernels, laws and strength of level k+1 and the stage k
of both grids; `ChainStep.reached_extend` says that a prefix which reaches the level k then
reaches the level k+1.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel.ChainStep

noncomputable section

variable {d : ℕ} {r : ClockRules d} {D₀ H β : ℝ} {R : ℕ} {hs : (r.schedule D₀ H β R).Valid}

/-- The strength of level k+1, the stage k and the data of level k+1 of a chain replaced by new
data on both grids. P2:L2993–3032. -/
def extend (D : Chain (r.schedule D₀ H β R) hs) (k : Fin (r.schedule D₀ H β R).J) (b' : ℝ)
    (N : ∀ ref, StageData ((r.schedule D₀ H β R).grid hs ref k) d)
    (K₁ : ∀ ref, Matrix ((r.schedule D₀ H β R).grid hs ref k).Y
      ((r.schedule D₀ H β R).grid hs ref k).Y ℝ)
    (κ' : Lattice → ℝ) : Chain (r.schedule D₀ H β R) hs where
  b := Function.update D.b ((k.val : ℤ) + 1) b'
  laws ref :=
    { U := Function.update (D.laws ref).U k.succ
        (((r.schedule D₀ H β R).grid hs ref k).nextEnergy r.φ r.t (D.b k.val) b'
          (D.incoming ref k).U (N ref).centres (N ref).Z)
      Zinitial := (D.laws ref).Zinitial
      Zstep := Function.update (D.laws ref).Zstep k (N ref).Z
      centres := Function.update (D.laws ref).centres k (N ref).centres
      Zterminal := (D.laws ref).Zterminal }
  K ref := Function.update (D.K ref) k.succ (K₁ ref)
  κ := Function.update D.κ k.succ κ'
  initial := D.initial
  steps ref := Function.update (D.steps ref) k (N ref).toMarkedStage
  allocation ref := Function.update (D.allocation ref) k (N ref).allocation
  terminal := D.terminal

/-- The strengths through level k are kept. -/
theorem extend_b_of_le (D : Chain (r.schedule D₀ H β R) hs) (k : Fin (r.schedule D₀ H β R).J)
    (b' : ℝ) (N : ∀ ref, StageData ((r.schedule D₀ H β R).grid hs ref k) d)
    (K₁ : ∀ ref, Matrix ((r.schedule D₀ H β R).grid hs ref k).Y
      ((r.schedule D₀ H β R).grid hs ref k).Y ℝ)
    (κ' : Lattice → ℝ) (j : ℤ) (hj : j ≤ (k.val : ℤ)) :
    (extend D k b' N K₁ κ').b j = D.b j :=
  Function.update_of_ne (by omega) _ _

/-- The strength of level k+1 is the new one. -/
theorem extend_b_new (D : Chain (r.schedule D₀ H β R) hs) (k : Fin (r.schedule D₀ H β R).J)
    (b' : ℝ) (N : ∀ ref, StageData ((r.schedule D₀ H β R).grid hs ref k) d)
    (K₁ : ∀ ref, Matrix ((r.schedule D₀ H β R).grid hs ref k).Y
      ((r.schedule D₀ H β R).grid hs ref k).Y ℝ)
    (κ' : Lattice → ℝ) :
    (extend D k b' N K₁ κ').b ((k.val : ℤ) + 1) = b' :=
  Function.update_self _ _ _

/-- A prefix which reaches the level k, extended by one stage with the properties of
`ClockRules.Steps`, reaches the level k+1. P2:L2993–3032. -/
theorem reached_extend (D : Chain (r.schedule D₀ H β R) hs)
    (k : Fin (r.schedule D₀ H β R).J) (hD : D.Reached r k.val) (θ : ℝ) (hθ : θ ∈ trialRange)
    (N : ∀ ref, StageData ((r.schedule D₀ H β R).grid hs ref k) d)
    (K₁ : ∀ ref, Matrix ((r.schedule D₀ H β R).grid hs ref k).Y
      ((r.schedule D₀ H β R).grid hs ref k).Y ℝ)
    (κ' : Lattice → ℝ)
    (hN : ∀ ref, r.Stage (D.b k.val) θ (D.incoming ref k) (N ref))
    (hC : ((r.schedule D₀ H β R).grid hs true k).ReferenceCentres r.t.τ (N true).centres)
    (hT : (N true).Translations)
    (hZ : ∀ ref, ∀ V ∈ chart r.t.τ,
      0 < ((r.schedule D₀ H β R).grid hs ref k).regularFactor r.φ r.t (D.b k.val)
        (D.incoming ref k).U (N ref).centres (N ref).Z V)
    (hS : ∀ ref Y Z, |θ * K₁ ref Y Z -
        GridSchur ((r.schedule D₀ H β R).grid hs ref k) r.φ (D.incoming ref k).K Y Z| ≤
      r.CL / D.b k.val * Real.exp (-r.csp * siteDist Y Z))
    (hL : r.Level (k.val + 1) (θ * D.b k.val)
      (((r.schedule D₀ H β R).grid hs false k).nextEnergy r.φ r.t (D.b k.val) (θ * D.b k.val)
        (D.incoming false k).U (N false).centres (N false).Z) (K₁ false)
      (((r.schedule D₀ H β R).grid hs true k).nextEnergy r.φ r.t (D.b k.val) (θ * D.b k.val)
        (D.incoming true k).U (N true).centres (N true).Z) (K₁ true) κ') :
    (extend D k (θ * D.b k.val) N K₁ κ').Reached r (k.val + 1) := by
  have hb : 0 < D.b k.val := hD.ratio.1 k.val le_rfl
  have hθ' : 1/2 ≤ θ ∧ θ ≤ 2 := hθ
  set D' := extend D k (θ * D.b k.val) N K₁ κ' with hD'
  have hbk : ∀ j : ℤ, j ≤ (k.val : ℤ) → D'.b j = D.b j :=
    fun j hj => extend_b_of_le D k _ N K₁ κ' j hj
  have hbn : D'.b ((k.val : ℤ) + 1) = θ * D.b k.val := extend_b_new D k _ N K₁ κ'
  have hb0 : D'.b 0 = D.b 0 := hbk 0 (by omega)
  -- the data of the levels other than k+1
  have hU : ∀ ref (i : Fin ((r.schedule D₀ H β R).J+1)), i.val ≤ k.val →
      (D'.laws ref).U i = (D.laws ref).U i := fun ref i hi =>
    Function.update_of_ne (fun h => by rw [h, Fin.val_succ] at hi; omega) _ _
  have hK : ∀ ref (i : Fin ((r.schedule D₀ H β R).J+1)), i.val ≤ k.val →
      D'.K ref i = D.K ref i := fun ref i hi =>
    Function.update_of_ne (fun h => by rw [h, Fin.val_succ] at hi; omega) _ _
  have hκ : ∀ i : Fin ((r.schedule D₀ H β R).J+1), i.val ≤ k.val → D'.κ i = D.κ i :=
    fun i hi => Function.update_of_ne (fun h => by rw [h, Fin.val_succ] at hi; omega) _ _
  -- the data of the stages
  have hst : ∀ ref (i : Fin (r.schedule D₀ H β R).J), i ≠ k →
      D'.steps ref i = D.steps ref i ∧ D'.allocation ref i = D.allocation ref i ∧
      (D'.laws ref).centres i = (D.laws ref).centres i ∧
      (D'.laws ref).Zstep i = (D.laws ref).Zstep i := fun ref i hi =>
    ⟨Function.update_of_ne hi _ _, Function.update_of_ne hi _ _,
      Function.update_of_ne hi _ _, Function.update_of_ne hi _ _⟩
  have hstk : ∀ ref, D'.steps ref k = (N ref).toMarkedStage ∧
      D'.allocation ref k = (N ref).allocation ∧
      (D'.laws ref).centres k = (N ref).centres ∧ (D'.laws ref).Zstep k = (N ref).Z := fun ref =>
    ⟨Function.update_self _ _ _, Function.update_self _ _ _, Function.update_self _ _ _,
      Function.update_self _ _ _⟩
  have hUn : ∀ ref, (D'.laws ref).U k.succ =
      ((r.schedule D₀ H β R).grid hs ref k).nextEnergy r.φ r.t (D.b k.val) (θ * D.b k.val)
        (D.incoming ref k).U (N ref).centres (N ref).Z := fun ref => Function.update_self _ _ _
  have hKn : ∀ ref, D'.K ref k.succ = K₁ ref := fun ref => Function.update_self _ _ _
  have hκn : D'.κ k.succ = κ' := Function.update_self _ _ _
  have hin : ∀ ref (i : Fin (r.schedule D₀ H β R).J), i.val ≤ k.val →
      D'.incoming ref i = D.incoming ref i := fun ref i hi => by
    unfold Chain.incoming
    rw [hU ref i.castSucc (by simpa using hi), hK ref i.castSucc (by simpa using hi)]
  -- a level is at most k, or it is k+1
  have hsplit : ∀ i : Fin ((r.schedule D₀ H β R).J+1), i.val ≤ k.val + 1 →
      i.val ≤ k.val ∨ i = k.succ := fun i hi => by
    rcases Nat.lt_or_ge k.val i.val with h | h
    · exact Or.inr (Fin.ext (by rw [Fin.val_succ]; omega))
    · exact Or.inl h
  constructor
  case start =>
    rw [hbk (-1) (by omega), hb0]
    exact hD.start
  case ratio =>
    constructor
    · intro i hi
      rcases Nat.lt_or_ge k.val i with h | h
      · have : (i : ℤ) = (k.val : ℤ) + 1 := by omega
        rw [this, hbn]
        exact mul_pos (by linarith [hθ'.1]) hb
      · rw [hbk i (by omega)]
        exact hD.ratio.1 i h
    · intro i hi
      rcases Nat.lt_or_ge i k.val with h | h
      · rw [hbk i (by omega), hbk ((i : ℤ) + 1) (by omega)]
        exact hD.ratio.2 i h
      · have : i = k.val := by omega
        subst this
        rw [hbk (k.val : ℤ) le_rfl, hbn, mul_div_cancel_right₀ θ hb.ne']
        exact hθ'
  case initial =>
    intro ref
    refine ⟨?_, (hD.initial ref).2⟩
    have h0 := (hD.initial ref).1
    rw [hU ref 0 (Nat.zero_le _)]
    exact h0
  case steps =>
    intro ref i hi
    rcases Nat.lt_or_ge i.val k.val with h | h
    · have hne : i ≠ k := fun e => by rw [e] at h; omega
      obtain ⟨h1, h2, h3, h4⟩ := hst ref i hne
      rw [h1, h2, h3, h4, hin ref i h.le, hbk (i.val : ℤ) (by omega),
        hbk ((i.val : ℤ) + 1) (by omega), hU ref i.succ (by rw [Fin.val_succ]; omega),
        hK ref i.succ (by rw [Fin.val_succ]; omega),
        hK ref i.castSucc (by rw [Fin.val_castSucc]; omega)]
      exact hD.steps ref i h
    · obtain rfl : i = k := Fin.ext (by omega)
      obtain ⟨h1, h2, h3, h4⟩ := hstk ref
      rw [h1, h2, h3, h4, hin ref i le_rfl, hbk (i.val : ℤ) le_rfl, hbn,
        mul_div_cancel_right₀ θ hb.ne', hUn ref, hKn ref,
        hK ref i.castSucc (by rw [Fin.val_castSucc])]
      have S := hN ref
      refine ⟨S.rules.1, S.rules.2, S.inputs, S.step, S.allocation, S.strength, rfl,
        fun V hV => ⟨hZ ref V hV, rfl⟩, S.centres, ?_, hS ref⟩
      rintro rfl
      exact hC
  case levels =>
    intro i hi
    rcases hsplit i hi with h | rfl
    · simp only [hU _ i h, hK _ i h, hκ i h, hbk (i.val : ℤ) (by omega)]
      exact hD.levels i h
    · have hv : ((k.succ.val : ℕ) : ℤ) = (k.val : ℤ) + 1 := by simp
      simp only [hUn, hKn, hκn, hv, hbn]
      refine ⟨fun ref => ?_, ⟨hL.symmetry, hL.pair⟩, hL.bound, hL.kernel, hL.strip,
        hL.affine⟩
      cases ref
      · exact hL.actual
      · exact hL.reference
  case jets =>
    intro i hi
    rcases hsplit i hi with h | rfl
    · simp only [hU _ i h, hκ i h, hbk (i.val : ℤ) (by omega)]
      exact hD.jets i h
    · have hv : ((k.succ.val : ℕ) : ℤ) = (k.val : ℤ) + 1 := by simp
      simp only [hUn, hκn, hv, hbn]
      exact hL.jets
  case first =>
    rw [hκ 0 (Nat.zero_le _), hb0]
    exact hD.first
  case symmetry =>
    refine ⟨hD.symmetry.1, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i.val k.val with h | h
    · have hne : i ≠ k := fun e => by rw [e] at h; omega
      rw [(hst true i hne).1]
      exact hD.symmetry.2 i h
    · obtain rfl : i = k := Fin.ext (by omega)
      rw [(hstk true).1]
      exact hT
  case lift =>
    intro x y
    rw [hκ 0 (Nat.zero_le _), hK true 0 (Nat.zero_le _)]
    exact hD.lift x y

end

end SigmaModel.ChainStep

module

public import SigmaModel.Proofs.Cal.ScalarBump.Steps

/-!
# Rotations and block translations of the whole reverse chain

For `CalScalarBump`; P2:L5016–5018. Both are instances of `Sym`.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Hist
open scoped ENNReal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

theorem three_le_n (hr : r.Valid) (hE : E.Valid r) : 3 ≤ s.n := by
  rw [hE.1.1]
  exact hr.1

theorem stepFacts (hr : r.Valid) (hE : E.Valid r) (k : Fin s.J) :
    letI := (D.steps true k).order
    StepFacts (s.grid hs true k) r.φ r.t ((D.laws true).U k.castSucc) ((D.laws true).centres k)
      (D.steps true k).data r.Cmove r.Pmove r.cDrop r.cPath := by
  let := (D.steps true k).order
  have h := (hE.1.2.2.2.2.2.2.1 true).2.2.1 k
  exact
    { three_le := three_le_n hr hE
      legal := grid_legal hE k
      guard := guards hE k.succ
      props := h.1
      smooth := h.2.1
      observation := ⟨_, _, h.2.2.1⟩ }

theorem rotation_U (hE : E.Valid r) (l : Fin (s.J+1)) :
    letI := s.levelNeZero hs true l
    ∀ (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n), ∀ q ∈ chart r.t.τ,
      (D.laws true).U l (rotConfig a q) = (D.laws true).U l q := by
  let := s.levelNeZero hs true l
  exact ((hE.1.2.2.2.2.2.2.2.1 l).1 true).1.2.1

theorem shift_U (hE : E.Valid r) (l : Fin (s.J+1)) :
    letI := s.levelNeZero hs true l
    ∀ (c : s.LevelSite true l), ∀ q ∈ chart r.t.τ,
      (D.laws true).U l (shift c q) = (D.laws true).U l q := by
  let := s.levelNeZero hs true l
  exact (hE.1.2.2.2.2.2.2.2.1 l).2.1.1.1

theorem lift_succ (k : Fin s.J) (c : (s.grid hs true k).Y) :
    lift s k.castSucc k.succ c =
      (((s.L * c.1.val : ℕ) : ZMod (s.grid hs true k).fine),
        ((s.L * c.2.val : ℕ) : ZMod (s.grid hs true k).fine)) := by
  have h : (k.succ : ℕ) - (k.castSucc : ℕ) = 1 := by simp
  have hcast (u : ℕ) : ((s.L^((k.succ : ℕ) - (k.castSucc : ℕ)) * u : ℕ) :
      ZMod (s.sideAt true k.castSucc)) = ((s.L * u : ℕ) : ZMod (s.sideAt true k.castSucc)) := by
    rw [h, pow_one]
  exact Prod.ext (hcast _) (hcast _)

/-- Rotation of the reverse step. -/
theorem steps_rotation (hr : r.Valid) (hE : E.Valid r) (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n)
    (k : Fin s.J) (V : Level s true k.succ) (hV : V ∈ levelSupport D r.t true k.succ)
    (hV' : rotConfig a V ∈ levelSupport D r.t true k.succ) :
    E.reverse.steps k (rotConfig a V) = (E.reverse.steps k V).map (rotConfig a) := by
  have : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
  have : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
  let := (D.steps true k).order
  have hRev := hE.2.2.2.2.1.2.1 k
  obtain ⟨Sstar, hcc⟩ := (hE.1.2.2.2.2.2.2.2.2.1 true k).2.2.2.2.2.2.2.2.1
  have h := (stepFacts hr hE k).rotation (D.b k.val) (hE.1.2.2.2.2.2.2.2.2.2.2.1.2.1 true k) a
    (rotation_U hE k.castSucc a) (fun W hW => hcc.2.1.1 W hW a) V (support_chart hE k.succ hV)
  exact (hRev _ hV').trans (h.trans (congrArg (fun m => Measure.map (rotConfig a) m)
    (hRev V hV)).symm)

/-- Block translation of the reverse step. -/
theorem steps_shift (hr : r.Valid) (hE : E.Valid r) (k : Fin s.J) (c : (s.grid hs true k).Y)
    (V : Level s true k.succ) (hV : V ∈ levelSupport D r.t true k.succ)
    (hV' : shift (n := s.n) (R := (s.grid hs true k).coarse) c V ∈
      levelSupport D r.t true k.succ) :
    E.reverse.steps k (shift (R := (s.grid hs true k).coarse) c V) =
      (E.reverse.steps k V).map
        (shift (R := (s.grid hs true k).fine) (lift s k.castSucc k.succ c)) := by
  have : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
  have : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
  let := (D.steps true k).order
  have hRev := hE.2.2.2.2.1.2.1 k
  have hS := ((hE.1.2.2.2.2.2.2.2.2.1 true k).2.2.2.2.2.2.2.2.2 rfl).1
  obtain ⟨Sm, hSm, hobs, hfine⟩ :=
    hE.1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 k (-c : (s.grid hs true k).Y)
  have hneg : lift s k.castSucc k.succ (-c : (s.grid hs true k).Y) =
      -(lift s k.castSucc k.succ c) := lift_neg hs (Fin.castSucc_le_succ k) c
  have h := (stepFacts hr hE k).translation (D.b k.val) c (lift s k.castSucc k.succ c) Sm hSm
    (fun x => (hfine x).trans (congrArg (fun z : (s.grid hs true k).X => x + z)
      ((lift_succ (hs := hs) k _).symm.trans hneg)))
    hobs (Q_shift hs r.φ (grid_legal hE) k c)
    (shift_U hE k.castSucc (lift s k.castSucc k.succ c))
    (fun W hW => funext fun x => by
      rw [lift_succ (hs := hs)]
      simp only [Nat.cast_mul]
      exact hS c W hW x)
    V (support_chart hE k.succ hV)
  exact (hRev _ hV').trans (h.trans (congrArg (fun m => Measure.map
    (shift (R := (s.grid hs true k).fine) (lift s k.castSucc k.succ c)) m) (hRev V hV)).symm)

section Initial

variable (hr : r.Valid) (hE : E.Valid r)

include hr hE

theorem initial_rotation (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n)
    (V : Level s true 0) (hV : V ∈ levelSupport D r.t true 0)
    (hV' : rotConfig a V ∈ levelSupport D r.t true 0) :
    E.reverse.initial (rotConfig a V) = (E.reverse.initial V).map (rotConfig a) := by
  have := s.levelNeZero hs true 0
  have : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
  let := (D.initial true).order
  have hRev := hE.2.2.2.2.1.1
  obtain ⟨-, ⟨hp, hsm, hinit, -, -⟩, -⟩ := hE.1.2.2.2.2.2.2.1 true
  have hrot := hE.1.2.2.2.2.2.2.2.2.2.2.1.1 true
  refine (hRev _ hV').trans (Eq.trans ?_ (congrArg (fun m => Measure.map (rotConfig a) m)
    (hRev V hV)).symm)
  obtain ⟨-, -, hchart, -, hout, hen, hcut, -⟩ := hinit
  have h3 : 3 ≤ s.sideAt true 0 := hs.2.2.2.2.2.2.2.2.1 true 0 (Nat.zero_le _)
  have hsym := (HistoryRotation.proof s.n (three_le_n hr hE) r.Cmove r.Pmove r.cDrop r.cPath
    hp.positive.1 hp.positive.2.2.1 hp.positive.2.2.2 _ h3 _ _ _ _ hp hsm hrot a
    (fun x => by rw [hchart]; exact Iff.rfl)
    (fun x => by
      rw [hout]
      change (Ecut r.t.rate x.1 < 8 * r.t.T) ↔ (Ecut r.t.rate (rotConfig a x.1) < 8 * r.t.T)
      rw [Ecut_rot])
    (fun x _ => by rw [hen, hen]; simp only [torusEnergy_rot])
    (fun z x _ => by rw [hcut, hcut])).2 (spinState V) (by rw [hchart]; exact Set.mem_univ _)
  have he : (rotConfig a (spinState V).1, rotConfig a (spinState V).2) =
      spinState (rotConfig a V) :=
    Prod.ext rfl (funext fun x => x.elim)
  exact ((congrArg _ he).symm.trans hsym.2.symm)

theorem initial_shift (c : s.LevelSite true 0)
    (V : Level s true 0) (hV : V ∈ levelSupport D r.t true 0)
    (hV' : shift (n := s.n) c V ∈ levelSupport D r.t true 0) :
    E.reverse.initial (shift c V) = (E.reverse.initial V).map (shift c) := by
  have := s.levelNeZero hs true 0
  have : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
  let := (D.initial true).order
  have hRev := hE.2.2.2.2.1.1
  obtain ⟨-, ⟨hp, hsm, hinit, -, -⟩, -⟩ := hE.1.2.2.2.2.2.2.1 true
  obtain ⟨Sm, hSm, hfine⟩ := hE.1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 (-c : s.LevelSite true 0)
  refine (hRev _ hV').trans (Eq.trans ?_ (congrArg (fun m => Measure.map (shift c) m)
    (hRev V hV)).symm)
  obtain ⟨-, -, hchart, -⟩ := hinit
  have h3 : 3 ≤ s.sideAt true 0 := hs.2.2.2.2.2.2.2.2.1 true 0 (Nat.zero_le _)
  have hfs (x : s.LevelSite true 0) : Sm.fine.symm x = x + c :=
    Sm.fine.symm_apply_eq.2 (by rw [hfine, add_neg_cancel_right])
  have hsym := (HistorySymmetry.proof s.n (three_le_n hr hE) r.Cmove r.Pmove r.cDrop r.cPath
    hp.positive.1 hp.positive.2.2.1 hp.positive.2.2.2 _ h3 _ _ _ _ hp hsm Sm hSm).2
    (spinState V) (by rw [hchart]; exact Set.mem_univ _)
  have hact : Sm.act (D.initial true).data (spinState V) = spinState (shift c V) :=
    Prod.ext (funext fun x => congrArg V (hfs x)) (funext fun x => x.elim)
  refine (congrArg (fun z => ((D.initial true).data.weights ∅).reverse z) hact).symm.trans
    (hsym.2.symm.trans ?_)
  congr 1
  funext p x
  exact congrArg p (hfs x)

end Initial

theorem continuous_rot {ι : Type*} {n : ℕ} (a : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Continuous (rotConfig a : Config ι n → Config ι n) := by
  have h : (rotConfig a : Config ι n → Config ι n) = fun q x => rotConfig a q x := rfl
  rw [h]
  refine continuous_pi fun x => Continuous.subtype_mk ?_ _
  exact a.continuous.comp (continuous_subtype_val.comp (continuous_apply x))

theorem weight_rot (hE : E.Valid r) (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) (l : Fin (s.J+1)) :
    letI := s.levelNeZero hs true l
    ∀ q, compactWeight r.t (D.b l.val) ((D.laws true).U l) (rotConfig a q) =
      compactWeight r.t (D.b l.val) ((D.laws true).U l) q := by
  let := s.levelNeZero hs true l
  intro q
  unfold compactWeight
  by_cases h : q ∈ chart r.t.τ
  · rw [ite_eq_left h, ite_eq_left ((chart_rot a r.t.τ q).2 h), rotation_U hE l a q h, V_rot]
    simp only [chi_rot]
  · rw [ite_eq_right h, ite_eq_right (mt (chart_rot a r.t.τ q).1 h)]

theorem weight_shift (hE : E.Valid r) (l : Fin (s.J+1)) (c : s.LevelSite true l) :
    letI := s.levelNeZero hs true l
    ∀ q, compactWeight r.t (D.b l.val) ((D.laws true).U l) (shift c q) =
      compactWeight r.t (D.b l.val) ((D.laws true).U l) q := by
  let := s.levelNeZero hs true l
  intro q
  unfold compactWeight
  by_cases h : q ∈ chart r.t.τ
  · have hprod : ∏ x, r.t.χ (shift c q) x = ∏ x, r.t.χ q x := by
      simp only [chi_shift]
      exact Equiv.prod_comp (Equiv.addRight c) (fun x => r.t.χ q x)
    rw [ite_eq_left h, ite_eq_left ((chart_shift c r.t.τ q).2 h), shift_U hE l c q h, V_shift,
      hprod]
  · rw [ite_eq_right h, ite_eq_right (mt (chart_shift c r.t.τ q).1 h)]

/-- Rotations form a symmetry of the reverse chain. -/
noncomputable def rotationSym (hr : r.Valid) (hE : E.Valid r) (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n)
    (w : Fin (s.J+1)) : Sym E r w :=
  have hsupp (l : Fin (s.J+1)) (V : Level s true l) (hV : V ∈ levelSupport D r.t true l) :
      (rotConfig a V : Level s true l) ∈ levelSupport D r.t true l :=
    support_map l (rotConfig a) (continuous_rot a) (weight_rot hE a l) V hV
  { T := fun _ => rotConfig a
    meas := fun _ => (continuous_rot a).measurable
    supp := fun l _ => hsupp l
    step := fun k _ V hV => steps_rotation hr hE a k V hV (hsupp _ V hV)
    initial := fun V hV => initial_rotation hr hE a V hV (hsupp _ V hV) }

theorem rotationSym_T (hr : r.Valid) (hE : E.Valid r) (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n)
    (w l : Fin (s.J+1)) (V : Level s true l) :
    (rotationSym hr hE a w).T l V = rotConfig a V := by
  unfold rotationSym
  rfl

/-- Translations by a level-`w` site form a symmetry of the chain below `w`. -/
noncomputable def shiftSym (hr : r.Valid) (hE : E.Valid r) (w : Fin (s.J+1))
    (c : s.LevelSite true w) : Sym E r w :=
  have hsupp (l : Fin (s.J+1)) (V : Level s true l) (hV : V ∈ levelSupport D r.t true l) :
      (shift (lift s l w c) V : Level s true l) ∈ levelSupport D r.t true l :=
    support_map l (shift (lift s l w c)) (continuous_shift _)
      (weight_shift hE l (lift s l w c)) V hV
  { T := fun l => shift (lift s l w c)
    meas := fun _ => (continuous_shift _).measurable
    supp := fun l _ => hsupp l
    step := fun k hk V hV => by
      have hcomp : lift s k.castSucc w c =
          lift s k.castSucc k.succ (lift s k.succ w c) :=
        (lift_comp hs (Fin.castSucc_le_succ k) hk c).symm
      refine (steps_shift hr hE k (lift s k.succ w c) V hV (hsupp _ V hV)).trans ?_
      exact congrArg (fun z : s.LevelSite true k.castSucc =>
        Measure.map (shift z) (E.reverse.steps k V)) hcomp.symm
    initial := fun V hV => initial_shift hr hE (lift s 0 w c) V hV (hsupp _ V hV) }

theorem shiftSym_T (hr : r.Valid) (hE : E.Valid r) (w l : Fin (s.J+1))
    (c : s.LevelSite true w) (V : Level s true l) :
    (shiftSym hr hE w c).T l V = shift (lift s l w c) V := by
  unfold shiftSym
  rfl

end SigmaModel.CalScalarBump

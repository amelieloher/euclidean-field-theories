module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Stiff.DiskExtension.Calculus
public import SigmaModel.Proofs.Compact.Quartic.Taylor
public import SigmaModel.Proofs.Pred.Incoming.QuadraticRegular
public import SigmaModel.Proofs.Compact.MinimumMatch.RemainderIncrement
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# The incoming energy and the history factor near the centres (P2:L2789–2794)

First and second derivatives of the incoming remainder, from `StepRegular` and the quartic
jet estimate, and of `log Z`, from the history estimates, in the form of bounds for `fderiv`
and `hess` in site directions.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Compact CompactQuartic Finset
open scoped Topology

private theorem jet_one {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (U : Config X n → ℝ) (q : Config X n) (x : X) (v : Amb n) :
    jet U q ![x] ![v] =
      fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb n)) (Pi.single x v) := by
  unfold jet
  rw [iteratedFDeriv_one_apply]
  rfl

private theorem jet_two {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (U : Config X n → ℝ) (q : Config X n) (x y : X) (v w : Amb n) :
    jet U q ![x, y] ![v, w] =
      hess (normalizedExtension U) (fun x => (q x : Amb n)) (Pi.single x v)
        (Pi.single y w) := by
  unfold jet hess
  rw [iteratedFDeriv_two_apply]
  rfl

private theorem dist_le_diameter {R : ℕ} (x y : Site R R) : siteDist x y ≤ diameter ![x, y] := by
  unfold diameter
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 le_rfl

private theorem le_sqrt_of_two {a s t : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : a ≤ t) :
    a ≤ Real.sqrt (s * t) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact mul_le_mul h1 h2 ha (ha.trans h1)

/-- The jets of the incoming remainder near a field of the chart. The constants do not
depend on the torus. -/
theorem remainder_bounds (n : ℕ) (hn : 3 ≤ n) (B csp M M' : ℝ) (hB : 0 < B)
    (hcsp : 0 < csp) (hM : 0 < M) (hM' : 0 < M') :
    ∃ DR τR : ℝ, 0 < DR ∧ 0 < τR ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      ∀ τ : ℝ, 0 < τ → τ ≤ τR → τ ≤ 1 →
      ∀ (b p : ℝ) (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
        Pred.StepRegular τ csp b (fun _ => M) M' p U K →
        (∀ x y, |K x y| ≤ B * Real.exp (-2 * csp * siteDist x y)) →
        ∀ q : Config (Site R R) n, q ∈ chart τ →
          ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (remainder K U))
            (fun x => (q x : Amb n)) ∧
          (∀ x v, ‖v‖ ≤ 1 → |fderiv ℝ (normalizedExtension (remainder K U))
            (fun x => (q x : Amb n)) (Pi.single x v)| ≤ DR * τ ^ 2) ∧
          (∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |hess (normalizedExtension (remainder K U))
            (fun x => (q x : Amb n)) (Pi.single x v) (Pi.single y w)| ≤
              τ * (DR * Real.exp (-(csp / 2) * siteDist x y))) := by
  obtain ⟨Dq, hDq, hquad⟩ := PredIncoming.quadratic_jet_estimates n hcsp hB
  set Creg : ℝ := M + M' + Dq with hCreg
  have hCreg0 : 0 < Creg := by positivity
  obtain ⟨DQ, η, τQ, hDQ, hη, hτQ, _, hQ⟩ :=
    CompactQuarticJets.proof n hn Creg csp B csp hCreg0 hcsp hB hcsp
  refine ⟨DQ + Real.sqrt (DQ * M), τQ, by positivity, hτQ, ?_⟩
  intro R _ hR τ hτ hτQ' hτ1 b p U K hstep hK q hq
  obtain ⟨hsm, hinv, hscalar, hjets⟩ := hstep
  have hrsm := CompactMinimumComparison.remainder_smooth U K hsm q hq
  have hsub {r : Config (Site R R) n} (hr : r ∈ chart τ) (m : ℕ) (I : Fin m → Site R R)
      (v : Fin m → Amb n) : jet U r I v =
      jet (remainder K U) r I v + jet (spinQuadratic K) r I v := by
    have h : jet (remainder K U) r I v = jet U r I v - jet (spinQuadratic K) r I v := by
      unfold jet
      rw [remainder_extension, iteratedFDeriv_sub_apply
        ((smooth_at_config hsm hr).of_le (WithTop.coe_le_coe.mpr le_top))
        ((smooth_at_config (quadratic_smooth K) hr).of_le (WithTop.coe_le_coe.mpr le_top))]
      rfl
    rw [h, sub_add_cancel]
  have hreg : IsRegularEnergy τ Creg csp U := by
    refine ⟨hsm, hinv, fun r hr m hm hm4 I v hv => ?_, fun r hr r' hr' m hm hm3 I v hv j s ha => ?_⟩
    · rw [hsub hr]
      have h1 := ((hjets m hm (le_trans hm4 (by norm_num)) I v hv r hr).1)
      have h2 := (hquad R K hK).1 r m hm hm4 I v hv
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    · rw [hsub hr, hsub hr', add_sub_add_comm]
      have h1 := (hjets m hm (le_trans hm3 (by norm_num)) I v hv r hr).2 r' hr' j s ha
      rw [ite_eq_left (show m < 8 by omega)] at h1
      have h2 := (hquad R K hK).2 r r' m hm3 I v hv j s ha
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [mul_comm, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  have hquart := (hQ R hR τ hτ hτQ' U K hreg hscalar hK).1 q hq τ hτ.le le_rfl
    (fun e => (hq e).le)
  refine ⟨hrsm, fun x v hv => ?_, fun x y v w hv hw => ?_⟩
  · have h := hquart 1 le_rfl (by norm_num) ![x] ![v] (fun j => by
      fin_cases j
      simpa using hv)
    rw [jet_one] at h
    have hd : diameter ![x] = 0 := by simp [diameter, siteDist]
    rw [hd, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
    refine h.trans ?_
    have h3 : τ ^ (4 - 1) ≤ τ ^ 2 := pow_le_pow_of_le_one hτ.le hτ1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left h3 hDQ.le).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith [Real.sqrt_nonneg (DQ * M)]
  · have hv' : ∀ j : Fin 2, ‖![v, w] j‖ ≤ 1 := fun j => by
      fin_cases j
      · simpa using hv
      · simpa using hw
    have h1 := hquart 2 (by norm_num) (by norm_num) ![x, y] ![v, w] hv'
    have h2 := (hjets 2 (by norm_num) (by norm_num) ![x, y] ![v, w] hv' q hq).1
    rw [jet_two] at h1 h2
    have hd : (siteDist x y : ℝ) ≤ diameter ![x, y] := by exact_mod_cast dist_le_diameter x y
    have h1' : |hess (normalizedExtension (remainder K U)) (fun x => (q x : Amb n))
        (Pi.single x v) (Pi.single y w)| ≤ DQ * τ ^ 2 := by
      refine h1.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_))
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hη.le (Nat.cast_nonneg _))
    have h2' : |hess (normalizedExtension (remainder K U)) (fun x => (q x : Amb n))
        (Pi.single x v) (Pi.single y w)| ≤ M * Real.exp (-csp * siteDist x y) := by
      refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM.le)
      have := mul_le_mul_of_nonneg_left hd hcsp.le
      linarith
    refine (le_sqrt_of_two (abs_nonneg _) h1' h2').trans ?_
    have he : DQ * τ ^ 2 * (M * Real.exp (-csp * siteDist x y)) =
        (DQ * M) * (τ * Real.exp (-(csp / 2) * siteDist x y)) ^ 2 := by
      have h : Real.exp (-(csp / 2) * siteDist x y) ^ 2 = Real.exp (-csp * siteDist x y) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [mul_pow, h]
      ring
    rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h3 : 0 ≤ DQ * (τ * Real.exp (-(csp / 2) * siteDist x y)) := by positivity
    linarith

/-- `log Z` as a function of the ambient fine field, at a fixed coarse field. -/
@[expose] noncomputable def historyLog {g : Grid} {d : ℕ} (D : Stiff.ConditionalData g d)
    (V : Config g.Y (d+1)) (w : g.X → Amb (d+1)) : ℝ :=
  Real.log (normalizedExtension (D.Z ∘ splitState) (Sum.elim w fun Y => (V Y : Amb (d+1))))

/-- The history estimates in site directions. -/
theorem history_bounds {g : Grid} {d : ℕ} (D : Stiff.ConditionalData g d) {Ch ch vh : ℝ}
    (h : D.HistoryControl Ch ch vh) (hvh : 0 ≤ vh) (V : Config g.Y (d+1))
    (hV : V ∈ chart (4 * D.tests.τ)) (q : Config g.X (d+1)) (hq : q ∈ chart D.tests.τ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (historyLog D V) (fun x => (q x : Amb (d+1))) ∧
    (∀ x v, ‖v‖ ≤ 1 → |fderiv ℝ (historyLog D V) (fun x => (q x : Amb (d+1)))
      (Pi.single x v)| ≤ Ch * Real.exp (-ch * D.b)) ∧
    (∀ x y v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |hess (historyLog D V) (fun x => (q x : Amb (d+1)))
      (Pi.single x v) (Pi.single y w)| ≤
        Ch * Real.exp (-ch * D.b) * Real.exp (-vh * siteDist (g.index x) (g.index y))) := by
  obtain ⟨_, hsm, hpos, _, hjet⟩ := h
  set f : (g.X ⊕ g.Y → Amb (d+1)) → ℝ :=
    normalizedExtension ((fun r => Real.log (D.Z r)) ∘ splitState) with hf
  set L : (g.X → Amb (d+1)) →L[ℝ] (g.X ⊕ g.Y → Amb (d+1)) :=
    ContinuousLinearMap.pi (Sum.elim (fun x => ContinuousLinearMap.proj x) fun _ => 0) with hL
  set c : g.X ⊕ g.Y → Amb (d+1) := Sum.elim (fun _ => 0) (fun Y => (V Y : Amb (d+1))) with hc
  have haff (w : g.X → Amb (d+1)) : Sum.elim w (fun Y => (V Y : Amb (d+1))) = L w + c := by
    funext z
    rcases z with x | Y <;> simp [hL, hc]
  have hsingle (x : g.X) (v : Amb (d+1)) : L (Pi.single x v) = Pi.single (Sum.inl x) v := by
    funext z
    rcases z with y | Y
    · by_cases h : y = x
      · subst y
        simp [hL]
      · simp [hL, h]
    · simp [hL]
  have hlog : historyLog D V = fun w => f (L w + c) := by
    funext w
    have he : f (L w + c) = Real.log (normalizedExtension (D.Z ∘ splitState) (L w + c)) := by
      rw [hf]
      unfold normalizedExtension
      split_ifs
      · rfl
      · rw [Real.log_zero]
    rw [he, ← haff]
    rfl
  have hr : (q, V) ∈ D.HistoryDomain := ⟨hq, hV⟩
  have hpt : (fun z => (joinState (q, V) z : Amb (d+1))) =
      L (fun x => (q x : Amb (d+1))) + c := by
    rw [← haff]
    funext z
    rcases z with x | Y <;> rfl
  have hopen : IsOpen (ambientChart (splitState ⁻¹' D.HistoryDomain :
      Set (Config (g.X ⊕ g.Y) (d+1)))) := by
    refine CompactLocalCentres.isOpen_ambientChart _ ?_
    have h1 : Continuous (splitState (X := g.X) (Y := g.Y) (n := d+1)) := by
      unfold splitState
      fun_prop
    refine IsOpen.preimage h1 (IsOpen.prod ?_ ?_)
    all_goals
      unfold chart
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun e => isOpen_lt ?_ continuous_const
      unfold chord
      fun_prop
  have hmem : (L (fun x => (q x : Amb (d+1))) + c) ∈
      ambientChart (splitState ⁻¹' D.HistoryDomain) := by
    rw [← hpt]
    refine ⟨fun z => spin_ne_zero _, ?_⟩
    have he : (fun z => unitSpin (joinState (q, V) z : Amb (d+1)) (spin_ne_zero _)) =
        joinState (q, V) := funext fun z => unitSpin_coe _
    rw [he]
    exact hr
  have hZ : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (D.Z ∘ splitState))
      (L (fun x => (q x : Amb (d+1))) + c) := hsm.contDiffAt (hopen.mem_nhds hmem)
  have hZ0 : normalizedExtension (D.Z ∘ splitState) (L (fun x => (q x : Amb (d+1))) + c) ≠
      0 := by
    rw [← hpt, normalizedExtension_coe]
    exact (hpos _ hr).ne'
  have hfs : ContDiffAt ℝ (⊤ : ℕ∞) f (L (fun x => (q x : Amb (d+1))) + c) := by
    have he : f = fun w => Real.log (normalizedExtension (D.Z ∘ splitState) w) := by
      funext w
      rw [hf]
      unfold normalizedExtension
      split_ifs
      · rfl
      · rw [Real.log_zero]
    rw [he]
    exact hZ.log hZ0
  have hf2 : ContDiffAt ℝ 2 f (L (fun x => (q x : Amb (d+1))) + c) :=
    hfs.of_le (WithTop.coe_le_coe.mpr le_top)
  have hbound (m : ℕ) (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb (d+1))
      (hm : Hist.admissibleJet I) (hv : ∀ j, ‖v j‖ ≤ 1) :
      |jet ((fun r => Real.log (D.Z r)) ∘ splitState) (joinState (q, V)) I v| ≤
        Ch * Real.exp (-ch * D.b) * Real.exp (-vh * diameter (Stiff.blockLabel g ∘ I)) := by
    have h := (hjet _ hr m I v hm hv).1
    refine h.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hCh : 0 ≤ Ch * Real.exp (-ch * D.b) := by
    by_contra hneg
    push Not at hneg
    by_cases hX : Nonempty g.X
    · obtain ⟨x⟩ := hX
      have h := hbound 1 ![Sum.inl x] ![0] ⟨le_rfl, Or.inl (by norm_num)⟩ (fun j => by
        fin_cases j
        simp)
      exact absurd ((abs_nonneg _).trans h) (not_le.mpr (mul_neg_of_neg_of_pos hneg
        (Real.exp_pos _)))
    · exact hX ⟨0⟩
  refine ⟨?_, fun x v hv => ?_, fun x y v w hv hw => ?_⟩
  · rw [hlog]
    exact ContDiffAt.comp (g := f) (f := fun w => L w + c) _ hfs
      (L.contDiff.contDiffAt.add contDiffAt_const)
  · have h := hbound 1 ![Sum.inl x] ![v] ⟨le_rfl, Or.inl (by norm_num)⟩ (fun j => by
      fin_cases j
      simpa using hv)
    rw [jet_one, hpt, ← hf] at h
    rw [hlog, fderiv_comp_affine L c (hf2.differentiableAt (by norm_num)), hsingle]
    refine h.trans (mul_le_of_le_one_right hCh (Real.exp_le_one_iff.mpr ?_))
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hvh (Nat.cast_nonneg _))
  · have h := hbound 2 ![Sum.inl x, Sum.inl y] ![v, w] ⟨by norm_num, Or.inl (by norm_num)⟩
      (fun j => by
        fin_cases j
        · simpa using hv
        · simpa using hw)
    rw [jet_two, hpt, ← hf] at h
    rw [hlog, hess_comp_affine L c hf2, hsingle, hsingle]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCh)
    have hd : siteDist (g.index x) (g.index y) ≤
        diameter (Stiff.blockLabel g ∘ ![Sum.inl x, Sum.inl y]) := by
      have he : Stiff.blockLabel g ∘ ![Sum.inl x, Sum.inl y] = ![g.index x, g.index y] := by
        funext j
        fin_cases j <;> rfl
      rw [he]
      exact dist_le_diameter _ _
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hd) hvh
    linarith

end SigmaModel.CentreDiskExtension

module

public import YMFlow.M2.Proofs.Output.GaugeT
public import YMFlow.M2.Proofs.Output.Box2
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Resolvent.Resolvent06

/-!
# Point symmetries on a torus: the algebra (Step 2 of l.output, 08:278)

For a point symmetry `σ` (shift `0`) on any lattice `R`: the link map `lkR σ` and the point map `ap σ` are
bijections (`lkEquiv`, `apEquiv`, with the inverse symmetry), `U^σ(e) = U(σe)^{±1}` (`pullR_eq`), the pull
commutes with gauge transformations (`pullR_gaugeAct`), it preserves Haar measure (`measurePreserving_pullE`),
and on the fine torus it maps the coarse points to the coarse points (`ap_coarsePt`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open MeasureTheory Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

section Gen

variable {R : Type} [CommRing R]

/-- The link map of a point symmetry on any lattice, the orientation forgotten. -/
def lkR (σ : PointSym) (e : Link R) : Link R := ((σ.toSym : Sym R).applyLink e).1

/-- The orientation bit of a point symmetry at a link. -/
def orR (σ : PointSym) (e : Link R) : Bool := ((σ.toSym : Sym R).applyLink e).2

theorem lkR_def (σ : PointSym) (x : Pt R) (i : Dir) :
    lkR σ (x, i) = (if σ.2 (σ.1 i) then (Lib.LatticeSym.ap σ x - unit (σ.1 i), σ.1 i) else (Lib.LatticeSym.ap σ x, σ.1 i)) := by
  unfold lkR
  simp only [Sym.applyLink, Lib.LatticeSym.ap, PointSym.toSym]
  split_ifs <;> rfl

theorem orR_def (σ : PointSym) (x : Pt R) (i : Dir) : orR σ (x, i) = !σ.2 (σ.1 i) := by
  unfold orR
  simp only [Sym.applyLink, PointSym.toSym]
  split_ifs with h <;> simp [h]

theorem lkR_mul (τ σ : PointSym) (e : Link R) : lkR (Lib.LatticeSym.mulPS τ σ) e = lkR τ (lkR σ e) := by
  obtain ⟨x, i⟩ := e
  by_cases h1 : σ.2 (σ.1 i) = true <;> by_cases h2 : τ.2 (τ.1 (σ.1 i)) = true <;>
    simp [lkR_def, Lib.LatticeSym.mulPS_perm, Lib.LatticeSym.mulPS_flip, h1, h2, Lib.LatticeSym.ap_mul, Lib.LatticeSym.ap_sub, Lib.LatticeSym.ap_unit]

theorem lkR_id (e : Link R) : lkR Lib.LatticeSym.idPS e = e := by
  obtain ⟨x, i⟩ := e
  simp [lkR_def, Lib.LatticeSym.idPS_perm, Lib.LatticeSym.idPS_flip, Lib.LatticeSym.ap_id]

/-- The link map as a bijection. -/
def lkEquiv (σ : PointSym) : Link R ≃ Link R where
  toFun := lkR σ
  invFun := lkR (inversePointSym σ)
  left_inv e := by rw [← lkR_mul, Lib.LatticeSym.mulPS_inv, lkR_id]
  right_inv e := by rw [← lkR_mul, Lib.LatticeSym.inv_mulPS, lkR_id]

theorem pullR_eq {G : Type} [Group G] (σ : PointSym) (U : Link R → G) (e : Link R) :
    (σ.toSym : Sym R).pull U e = if orR σ e then U (lkR σ e) else (U (lkR σ e))⁻¹ := rfl

theorem pullR_gaugeAct (σ : PointSym) (g : Gauge R N) (U : Field R (SU N)) :
    (σ.toSym : Sym R).pull (gaugeAct g U) =
      gaugeAct (fun x => g (Lib.LatticeSym.ap σ x)) ((σ.toSym : Sym R).pull U) := by
  funext e
  obtain ⟨x, i⟩ := e
  have hu := Lib.LatticeSym.ap_unit (R := R) σ i
  rw [pullR_eq]
  simp only [gaugeAct, Link.tgt]
  rw [pullR_eq]
  simp only [lkR_def, orR_def, Lib.LatticeSym.ap_add, hu]
  by_cases h : σ.2 (σ.1 i) = true
  · simp only [h, if_true, Bool.not_true, Bool.false_eq_true, if_false, mul_inv_rev, inv_inv]
    simp [mul_assoc, sub_eq_add_neg]
  · simp only [h, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    simp [mul_assoc]

theorem absSU_pull (σ : PointSym) (U : Field R (SU N)) (e : Link R) :
    absSU ((σ.toSym : Sym R).pull U e) = absSU (U (lkR σ e)) := by
  rw [pullR_eq]
  split_ifs
  · rfl
  · exact Lib.Resolvent.absSU_inv _

theorem pull_small_iff (σ : PointSym) (U : Field R (SU N)) (r : ℝ) :
    (∀ e, absSU ((σ.toSym : Sym R).pull U e) ≤ r) ↔ ∀ e, absSU (U e) ≤ r := by
  simp only [absSU_pull]
  constructor
  · intro h e
    have := h ((lkEquiv σ).symm e)
    rwa [show lkR σ ((lkEquiv σ).symm e) = e from (lkEquiv σ).apply_symm_apply e] at this
  · intro h e
    exact h _

end Gen

/-! ## Haar measure -/

/-- `g` if `b`, else `g⁻¹`. -/
def sgnG (b : Bool) (g : SU N) : SU N := if b then g else g⁻¹

theorem sgnG_sgnG (b : Bool) (g : SU N) : sgnG b (sgnG b g) = g := by
  cases b <;> simp [sgnG]

theorem measurable_sgnG (b : Bool) : Measurable (sgnG (N := N) b) := by
  cases b
  · exact measurable_inv
  · exact measurable_id

/-- The reindexing with inversions as a measurable equivalence. -/
def reEquiv {E : Type} (π : E ≃ E) (s : E → Bool) : (E → SU N) ≃ᵐ (E → SU N) where
  toFun U e := sgnG (s e) (U (π e))
  invFun V e := sgnG (s (π.symm e)) (V (π.symm e))
  left_inv U := by funext e; simp [sgnG_sgnG]
  right_inv V := by funext e; simp [sgnG_sgnG]
  measurable_toFun := measurable_pi_lambda _ fun e => (measurable_sgnG _).comp (measurable_pi_apply _)
  measurable_invFun := measurable_pi_lambda _ fun e => (measurable_sgnG _).comp (measurable_pi_apply _)

theorem measurePreserving_reEquiv {E : Type} [Fintype E] (π : E ≃ E) (s : E → Bool) :
    MeasurePreserving (reEquiv (N := N) π s) (Measure.pi fun _ : E => haarSU N)
      (Measure.pi fun _ : E => haarSU N) := by
  haveI := isProbabilityMeasure_haarSU N
  have hs : ∀ b : Bool, MeasurePreserving (sgnG (N := N) b) (haarSU N) (haarSU N) := by
    intro b
    cases b
    · exact ⟨measurable_inv, (@Lib.Haar.inv_haar _)⟩
    · exact MeasurePreserving.id _
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : E => SU N) π.symm)
      (Measure.pi fun _ : E => haarSU N) (Measure.pi fun _ : E => haarSU N) :=
    measurePreserving_piCongrLeft (α := fun _ : E => SU N) (fun _ => haarSU N) π.symm
  have h2 : MeasurePreserving (fun (a : E → SU N) (e : E) => sgnG (s e) (a e))
      (Measure.pi fun _ : E => haarSU N) (Measure.pi fun _ : E => haarSU N) :=
    measurePreserving_pi (fun _ : E => haarSU N) (fun _ : E => haarSU N)
      (f := fun e => (sgnG (s e) : SU N → SU N)) fun e => hs (s e)
  convert h2.comp h1 using 1
  funext U e
  simp [reEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- The pull by a point symmetry on a torus, as a measurable equivalence. -/
def pullE (σ : PointSym) (L : ℕ+) : Field (Torus L) (SU N) ≃ᵐ Field (Torus L) (SU N) :=
  reEquiv (lkEquiv σ) (orR σ)

theorem pullE_apply (σ : PointSym) {L : ℕ+} (U : Field (Torus L) (SU N)) :
    pullE σ L U = (σ.toSym : Sym (Torus L)).pull U := by
  funext e
  rw [pullR_eq]
  simp only [pullE, reEquiv, sgnG]
  rfl

theorem measurePreserving_pullE (σ : PointSym) (L : ℕ+) :
    MeasurePreserving (pullE (N := N) σ L) (haarField L) (haarField L) :=
  measurePreserving_reEquiv _ _

/-! ## The coarse points -/

theorem coarse_neg (b : ℕ) {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (a : ZMod Lc) :
    ((b * (-a).val : ℕ) : ZMod Lf) = -((b * a.val : ℕ) : ZMod Lf) := by
  have := coarse_cast b h (-a) a
  rw [neg_add_cancel, ZMod.val_zero, mul_zero, Nat.cast_zero] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem ap_coarsePt (σ : PointSym) {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) :
    Lib.LatticeSym.ap σ (coarsePt h y) = coarsePt h (Lib.LatticeSym.ap σ y) := by
  funext k
  simp only [Lib.LatticeSym.ap_def, coarsePt]
  split_ifs
  · rw [neg_one_mul, neg_one_mul, coarse_neg b h]
  · rw [one_mul, one_mul]

theorem lift_toSym (σ : PointSym) {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) :
    (σ.toSym : Sym (Torus Lc)).lift h = (σ.toSym : Sym (Torus Lf)) := by
  simp only [Sym.lift, PointSym.toSym, Lib.Graphs.coarsePt_zero]

end YMFlow.M2.Proofs.Output

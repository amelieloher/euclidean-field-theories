module

public import SigmaModel.Proofs.Step.RestoreExponent.EnergyGeometry
public import SigmaModel.Proofs.Step.RestoreExponent.EnergySums
public import SigmaModel.Proofs.Step.FormalContraction.Square

/-! Square covariance of the anchored energy, RestoreExponent (L2068–L2073). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical StepSymmetry FormalContraction

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

@[expose] noncomputable def rootAnchor (Y : Lattice) (V : Config Lattice n) : ℝ :=
  ∑' l : Triple, Periods.plane.mask R.geom.rStar R.u V l.1 *
    R.rootPart Y l.1 l.2.1 l.2.2 V

@[expose] noncomputable def chordAnchor (Y : Lattice) (V : Config Lattice n) : ℝ :=
  ∑' e : Edge, coarseEndWeight Periods.plane e Y / 2 * R.geom.c₀ *
    ‖Periods.plane.diff V e‖ ^ 2

private theorem rootPart_move {φ : Lattice ≃ Lattice} (E : EdgeMove Periods.plane φ)
    (hK : KernelMoved E.edge E.edge E.sign E.sign
      (fun e f => R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2))
    (Y : Lattice) (e f h : Edge) (V : Config Lattice n) :
    R.rootPart (φ Y) (E.edge e) (E.edge f) (E.edge h) V =
      R.rootPart Y e f h (fun x => V (φ x)) := by
  let K := fun e f : Edge => R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2
  change coarseEndWeight Periods.plane (E.edge e) (φ Y) / 2 *
      (K (E.edge e) (E.edge f) * K (E.edge e) (E.edge h)) *
      inner ℝ (Periods.plane.diff V (E.edge f)) (Periods.plane.diff V (E.edge h)) = _
  have hk (a b : Edge) : K (E.edge a) (E.edge b) =
      E.sign a * E.sign b * K a b := hK a b
  rw [E.coarseWeight_move, hk e f, hk e h]
  unfold Restoration.rootPart
  simp only [diff_move E, real_inner_smul_left, real_inner_smul_right]
  change _ = coarseEndWeight Periods.plane e Y / 2 * (K e f * K e h) * _
  rw [show E.sign e * E.sign f * K e f * (E.sign e * E.sign h * K e h) =
    (E.sign e * E.sign e) * (E.sign f * E.sign h * (K e f * K e h)) by ring,
    E.sign_sq, one_mul]
  ring

private theorem rootAnchor_move {φ : Lattice ≃ Lattice} (E : EdgeMove Periods.plane φ)
    (hK : KernelMoved E.edge E.edge E.sign E.sign
      (fun e f => R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2))
    (hD : ∀ e f, bondDist (planeEdgeEquiv (E.edge e)) (planeEdgeEquiv (E.edge f)) =
      bondDist (planeEdgeEquiv e) (planeEdgeEquiv f))
    (Y : Lattice) (V : Config Lattice n) :
    rootAnchor R Y (fun x => V (φ x)) = rootAnchor R (φ Y) V := by
  unfold rootAnchor
  rw [← (E.edge.prodCongr (E.edge.prodCongr E.edge)).tsum_eq
    (fun l : Triple => Periods.plane.mask R.geom.rStar R.u V l.1 *
      R.rootPart (φ Y) l.1 l.2.1 l.2.2 V)]
  apply tsum_congr
  intro l
  change _ = Periods.plane.mask R.geom.rStar R.u V (E.edge l.1) *
    R.rootPart (φ Y) (E.edge l.1) (E.edge l.2.1) (E.edge l.2.2) V
  rw [← mask_move E hD, rootPart_move R E hK]

private theorem chordAnchor_move {φ : Lattice ≃ Lattice} (E : EdgeMove Periods.plane φ)
    (Y : Lattice) (V : Config Lattice n) :
    chordAnchor R Y (fun x => V (φ x)) = chordAnchor R (φ Y) V := by
  unfold chordAnchor
  rw [← E.edge.tsum_eq (fun e => coarseEndWeight Periods.plane e (φ Y) / 2 *
    R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2)]
  apply tsum_congr
  intro e
  rw [E.coarseWeight_move, diff_move E, norm_smul]
  unfold EdgeMove.sign
  split <;> simp

private theorem invariant_code {A : Type} (F : (Lattice → A) → ℝ)
    (sym : Finset (Bool × Bool × Bool)) (hs : sym = Finset.univ ∨ sym = turnCodes)
    (hQ : ∀ q, F (fun x => q (quarterTurn x)) = F q)
    (hS : sym = Finset.univ → ∀ q, F (fun x => q (swapAxes x)) = F q)
    (γ : Bool × Bool × Bool) (hγ : γ ∈ sym) (q : Lattice → A) :
    F (fun x => q (symMap γ x)) = F q := by
  have hQ2 := (hQ (fun x => q (quarterTurn x))).trans (hQ q)
  have hQ3 := (hQ (fun x => q (quarterTurn (quarterTurn x)))).trans hQ2
  have hS' (h : sym = Finset.univ) := hS h q
  have hQSw (h : sym = Finset.univ) := (hS h (fun x => q (quarterTurn x))).trans (hQ q)
  have hSwQ (h : sym = Finset.univ) := (hQ (fun x => q (swapAxes x))).trans (hS h q)
  have hQ2Sw (h : sym = Finset.univ) :=
    (hS h (fun x => q (quarterTurn (quarterTurn x)))).trans hQ2
  rcases γ with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c
  · convert (rfl : F q = F q) using 1
    congr 1
    funext x
    congr 1
    funext i
    fin_cases i <;> simp [symMap_apply]
  · have h : sym = Finset.univ := by
      rcases hs with h | h
      · exact h
      · simp [h, turnCodes] at hγ
    convert hSwQ h using 1
    congr 1
  · have h : sym = Finset.univ := by
      rcases hs with h | h
      · exact h
      · simp [h, turnCodes] at hγ
    convert hQSw h using 1
    congr 1
  · convert hQ2 using 1
    congr 1
  · have h : sym = Finset.univ := by
      rcases hs with h | h
      · exact h
      · simp [h, turnCodes] at hγ
    convert hS' h using 1
    congr 1
  · convert hQ3 using 1
    congr 1
    funext x
    congr 1
    funext i
    fin_cases i <;> simp [symMap_apply, quarterTurn]
  · convert hQ q using 1
    congr 1
  · have h : sym = Finset.univ := by
      rcases hs with h | h
      · exact h
      · simp [h, turnCodes] at hγ
    convert hQ2Sw h using 1
    congr 1

private theorem anchor_turned (F : Lattice → Config Lattice n → ℝ)
    (hTrans : ∀ Y q, F 0 (fun x => q (x + Y)) = F Y q)
    (hQ : ∀ q, F 0 (fun x => q (quarterTurn x)) = F 0 q)
    (hS : R.sym = Finset.univ → ∀ q, F 0 (fun x => q (swapAxes x)) = F 0 q)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (Y : Lattice) (γ : Bool × Bool × Bool) (hγ : γ ∈ R.sym) (q : Config Lattice n) :
    F Y (Restoration.turned γ Y q) = F Y q := by
  rw [← hTrans Y (Restoration.turned γ Y q), ← hTrans Y q]
  simpa [Restoration.turned, add_comm Y] using
    invariant_code (F 0) R.sym hs hQ hS γ hγ (fun x => q (x + Y))

theorem rootAnchor_turned {ε : EdgeCoef}
    (hgeom : ∀ e f : Edge, R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 =
      edgeKer ε e f) (hQ : ε.IsTurnInvariant)
    (hS : R.sym = Finset.univ → ε.swap = ε) (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (Y : Lattice) (γ : Bool × Bool × Bool) (hγ : γ ∈ R.sym) (q : Config Lattice n) :
    rootAnchor R Y (Restoration.turned γ Y q) = rootAnchor R Y q := by
  apply anchor_turned R _ _ _ _ hs Y γ hγ q
  · intro Y q
    have hm : KernelMoved (EdgeMove.shift Periods.plane Y).edge
      (EdgeMove.shift Periods.plane Y).edge (EdgeMove.shift Periods.plane Y).sign
      (EdgeMove.shift Periods.plane Y).sign
      (fun e f => R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2) := by
      intro e f
      change R.geom.edge R.lvl (toPlane ((f.1 + Y) - (e.1 + Y))) e.2 f.2 =
        1 * 1 * R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2
      rw [add_sub_add_right_eq_sub, one_mul, one_mul]
    simpa using rootAnchor_move R (EdgeMove.shift Periods.plane Y) hm (bondDist_shift Y) 0 q
  · intro q
    have hm : KernelMoved (turnEdges 0).edge (turnEdges 0).edge (turnEdges 0).sign
        (turnEdges 0).sign
        (fun e f => R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2) := by
      intro e f
      simp only [hgeom]
      exact turn_root 0 hQ e f
    have hz : quarterTurn (0 : Lattice) = 0 := by funext i; fin_cases i <;> rfl
    simpa [quarterEquiv, hz] using rootAnchor_move R (turnEdges 0) hm bondDist_turn 0 q
  · intro h q
    have hm : KernelMoved swapEdges.edge swapEdges.edge swapEdges.sign swapEdges.sign
        (fun e f => R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2) := by
      intro e f
      simp only [hgeom]
      exact swap_root (hS h) e f
    have hz : swapAxes (0 : Lattice) = 0 := by funext i; fin_cases i <;> rfl
    have hh := rootAnchor_move R swapEdges hm bondDist_swap 0 q
    change rootAnchor R 0 (fun x => q (swapAxes x)) = rootAnchor R (swapAxes 0) q at hh
    simpa only [hz] using hh

theorem chordAnchor_turned (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (Y : Lattice) (γ : Bool × Bool × Bool) (hγ : γ ∈ R.sym) (q : Config Lattice n) :
    chordAnchor R Y (Restoration.turned γ Y q) = chordAnchor R Y q := by
  apply anchor_turned R _ _ _ _ hs Y γ hγ q
  · intro Y q
    simpa using chordAnchor_move R (EdgeMove.shift Periods.plane Y) 0 q
  · intro q
    have hz : quarterTurn (0 : Lattice) = 0 := by funext i; fin_cases i <;> rfl
    simpa [quarterEquiv, hz] using chordAnchor_move R (turnEdges 0) 0 q
  · intro _ q
    have hz : swapAxes (0 : Lattice) = 0 := by funext i; fin_cases i <;> rfl
    have hh := chordAnchor_move R swapEdges 0 q
    change chordAnchor R 0 (fun x => q (swapAxes x)) = chordAnchor R (swapAxes 0) q at hh
    simpa only [hz] using hh

end SigmaModel.RestoreExponentProof



module

public import SigmaModel.Proofs.Obs.Isometry.MapEquivariance

/-!
# Translation, rotation and reflected-pair symmetry of the completed maps
(Isometry, L946, L6699–L6704).
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift StepSymmetry
open scoped Matrix

local infixr:75 " ⬝ " => kerMul

noncomputable section

variable {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F} {a B lam : ℝ}
    (d : DefectFamily A p a B) {q : CorrectedFamily p lam}
    (R : RootFamily q) (first : Bool) (s : StepInput A p a B)

private theorem plaque_factor_conj {s' : StepInput A p a B} (e : EdgeOf Lattice ≃ EdgeOf Lattice)
    (f : Lattice ≃ Lattice) (se : EdgeOf Lattice → ℝ) (sf : Lattice → ℝ)
    (he : ∀ x, se x * se x = 1) (hf : ∀ y, sf y * sf y = 1)
    (hS : conjKernel f f sf sf (convKer (scalarRoot (d.a₂ lam first s'))) =
      convKer (scalarRoot (d.a₂ lam first s)))
    (hC : conjKernel f e sf se curlKer = curlKer)
    (hJ : conjKernel e e se se (edgeKer s'.J') = edgeKer s.J') :
    conjKernel f e sf se (plaquetteFactor (lam := lam) d first s') =
      plaquetteFactor (lam := lam) d first s := by
  rw [plaquetteFactor, plaquetteFactor, ← conj_product f f e sf sf se hf, hS,
    ← conj_product f e e sf se se he, hC, hJ]

theorem completed_translation (Z : Lattice) :
    let O := completedOps d R first s
    (∀ i e j f, O.isoM (Sum.inl (i, (e + s.g.mat *ᵥ Z, j)))
      (f.1, (f.2.1 + Z, f.2.2)) = O.isoM (Sum.inl (i, (e, j))) f) ∧
    (∀ h f : RowOf Lattice, O.isoN (Sum.inl (h.1, (h.2.1 + Z, h.2.2)))
      (f.1, (f.2.1 + Z, f.2.2)) = O.isoN (Sum.inl h) f) ∧
    ∀ Y (f : RowOf Lattice), O.isoN (Sum.inr (Y + Z))
      (f.1, (f.2.1 + Z, f.2.2)) = O.isoN (Sum.inr Y) f := by
  let e := (StepSymmetry.EdgeMove.shift Periods.plane (s.g.mat *ᵥ Z)).edge
  let f := (StepSymmetry.EdgeMove.shift Periods.plane Z).edge
  let v := Equiv.addRight Z
  have hshift (z : Lattice) (β : EdgeCoef) :=
    conj_of_moved (fun _ => one_mul _) (fun _ => one_mul _) (edgeKer_shift z β)
  have hA := conj_tall e (fun _ => 1) (fun _ => one_mul _) R.c₀
    (hshift (s.g.mat *ᵥ Z) (inputRoot R first s))
  have hA' := conj_tall f (fun _ => 1) (fun _ => one_mul _) R.c₀
    (hshift Z (R.root s.κ'))
  have hI := hshift (s.g.mat *ᵥ Z) (correctedInv (if first then 0 else lam) s.J)
  have hI' := hshift Z (correctedInv lam s.J')
  have hT : conjKernel e f (fun _ => 1) (fun _ => 1) s.T = s.T := by
    funext x y
    change 1 * 1 * s.T (x.1 + s.g.mat *ᵥ Z, x.2) (y.1 + Z, y.2) = _
    rw [one_mul, one_mul, s.map_shift]
  have hS : conjKernel v v (fun _ => 1) (fun _ => 1)
      (convKer (scalarRoot (d.a₂ lam first s))) =
        convKer (scalarRoot (d.a₂ lam first s)) := by
    funext X Y
    change 1 * 1 * scalarRoot (d.a₂ lam first s) (Y + Z - (X + Z)) = _
    simp [convKer]
  have hC : conjKernel v f (fun _ => 1) (fun _ => 1) curlKer = curlKer := by
    funext Y e
    change 1 * 1 * curlKer (Y+Z) (e.1+Z,e.2) = _
    rw [one_mul, one_mul, curl_translate]
  have hF := plaque_factor_conj (lam := lam) d first s f v (fun _ => 1) (fun _ => 1)
    (fun _ => one_mul _) (fun _ => one_mul _) hS hC (hshift Z s.J')
  obtain ⟨hm, hn, hp⟩ := map_conjugations (d := d) R first s s e f v (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => one_mul _) (fun _ => one_mul _) hA hA' hI hI' hT hF
  refine ⟨?_, ?_, ?_⟩
  · intro i e' j r
    have h := moved_of_conj (fun _ => one_mul _) (fun _ => one_mul _) hm (i,(e',j)) r
    change (completedOps d R first s).isoM (Sum.inl (i, (e' + s.g.mat *ᵥ Z, j)))
      (r.1, (r.2.1 + Z, r.2.2)) = 1 * 1 * _ at h
    simpa only [one_mul] using h
  · intro h r
    have he := moved_of_conj (fun _ => one_mul _) (fun _ => one_mul _) hn h r
    change (completedOps d R first s).isoN (Sum.inl (h.1,(h.2.1+Z,h.2.2)))
      (r.1,(r.2.1+Z,r.2.2)) = 1 * 1 * _ at he
    simpa only [one_mul] using he
  · intro Y r
    have he := moved_of_conj (fun _ => one_mul _) (fun _ => one_mul _) hp Y r
    change (completedOps d R first s).isoN (Sum.inr (Y+Z))
      (r.1,(r.2.1+Z,r.2.2)) = 1 * 1 * _ at he
    simpa only [one_mul] using he

/-- All quarter-turn clauses follow from the covariance of the scalar
plaquette root and the preliminary edge map. -/
theorem completed_turn (hfirst : first = true → s.κ = laplaceForm)
    (hscalar : ∀ z, scalarRoot (d.a₂ lam first s) (quarterTurn z) =
      scalarRoot (d.a₂ lam first s) z) :
    let O := completedOps d R first s
    (∀ i e f, O.isoM (Sum.inl (i, ((turnEdge e).1 + s.g.offset, (turnEdge e).2)))
      (f.1, turnEdge f.2) = turnSign e.2 * turnSign f.2.2 * O.isoM (Sum.inl (i, e)) f) ∧
    (∀ h f : RowOf Lattice, O.isoN (Sum.inl (h.1, turnEdge h.2)) (f.1, turnEdge f.2) =
      turnSign h.2.2 * turnSign f.2.2 * O.isoN (Sum.inl h) f) ∧
    ∀ Y (f : RowOf Lattice), O.isoN (Sum.inr (quarterTurn Y - unitStep 0))
      (f.1, turnEdge f.2) = turnSign f.2.2 * O.isoN (Sum.inr Y) f := by
  let E := turnEdges s.g.offset
  let G := turnEdges 0
  let v := StepSymmetry.quarterEquiv.trans (Equiv.addRight (-unitStep 0))
  have hroot (c : Lattice) {β : EdgeCoef} (h : β.IsTurnInvariant) :=
    conj_of_moved (turnEdges c).sign_sq (turnEdges c).sign_sq (turn_root c h)
  have hA := conj_tall E.edge E.sign E.sign_sq R.c₀
    (hroot s.g.offset (input_root_data R first s hfirst).turn)
  have hA' := conj_tall G.edge G.sign G.sign_sq R.c₀
    (hroot 0 (R.data _ s.form').turn)
  have hI := hroot s.g.offset (correctedInv_turn (if first then 0 else lam) (p.J_turn s.form))
  have hI' := hroot 0 (correctedInv_turn lam (p.J_turn s.form'))
  have hT : conjKernel E.edge G.edge E.sign G.sign s.T = s.T := by
    apply conj_of_moved E.sign_sq G.sign_sq
    intro e f
    change s.T ((turnEdge e).1 + s.g.offset, (turnEdge e).2)
      ((turnEdge f).1 + 0, (turnEdge f).2) = _
    simpa only [E, G, add_zero, turn_sign, Prod.eta] using s.map_turn e f
  have hS : conjKernel v v (fun _ => 1) (fun _ => 1)
      (convKer (scalarRoot (d.a₂ lam first s))) =
        convKer (scalarRoot (d.a₂ lam first s)) := by
    funext X Y
    change 1 * 1 * scalarRoot (d.a₂ lam first s)
      (quarterTurn Y + (-unitStep 0) - (quarterTurn X + (-unitStep 0))) = _
    rw [one_mul, one_mul, add_sub_add_right_eq_sub, ← StepSymmetry.quarter_sub, hscalar]
    rfl
  have hC : conjKernel v G.edge (fun _ => 1) G.sign curlKer = curlKer := by
    apply conj_of_moved (fun _ => one_mul _) G.sign_sq
    intro Y e
    change curlKer (quarterTurn Y + (-unitStep 0)) ((turnEdge e).1 + 0, (turnEdge e).2) = _
    simpa only [G, ← sub_eq_add_neg, add_zero, one_mul, turn_sign, Prod.eta] using curl_turn Y e
  have hF := plaque_factor_conj (lam := lam) d first s G.edge v G.sign (fun _ => 1)
    G.sign_sq (fun _ => one_mul _) hS hC (hroot 0 (p.J_turn s.form'))
  obtain ⟨hm, hn, hp⟩ := map_conjugations (d := d) R first s s E.edge G.edge v E.sign G.sign
    (fun _ => 1) E.sign_sq G.sign_sq hA hA' hI hI' hT hF
  refine ⟨?_, ?_, ?_⟩
  · intro i e f
    have h := moved_of_conj (fun r => E.sign_sq r.2) (fun r => G.sign_sq r.2) hm (i,e) f
    change (completedOps d R first s).isoM
      (Sum.inl (i, ((turnEdge e).1 + s.g.offset, (turnEdge e).2)))
      (f.1, ((turnEdge f.2).1 + 0, (turnEdge f.2).2)) = _ at h
    simpa only [E, G, add_zero, turn_sign, Prod.eta] using h
  · intro h f
    have he := moved_of_conj (fun r => G.sign_sq r.2) (fun r => G.sign_sq r.2) hn h f
    change (completedOps d R first s).isoN (Sum.inl (h.1, ((turnEdge h.2).1 + 0, (turnEdge h.2).2)))
      (f.1, ((turnEdge f.2).1 + 0, (turnEdge f.2).2)) = _ at he
    simpa only [E, G, add_zero, turn_sign, Prod.eta] using he
  · intro Y f
    have he := moved_of_conj (fun _ => one_mul _) (fun r => G.sign_sq r.2) hp Y f
    change (completedOps d R first s).isoN (Sum.inr (quarterTurn Y + (-unitStep 0)))
      (f.1, ((turnEdge f.2).1 + 0, (turnEdge f.2).2)) = _ at he
    simpa only [G, ← sub_eq_add_neg, add_zero, one_mul, turn_sign, Prod.eta] using he

theorem completed_covariant (hfirst : first = true → s.κ = laplaceForm)
    (hscalar : ∀ z, scalarRoot (d.a₂ lam first s) (quarterTurn z) =
      scalarRoot (d.a₂ lam first s) z) : (completedOps d R first s).IsCovariant s.g := by
  obtain ⟨h₁, h₂, h₃⟩ := completed_turn d R first s hfirst hscalar
  exact ⟨fun Z => (completed_translation d R first s Z).1,
    fun Z => (completed_translation d R first s Z).2.1,
    fun Z => (completed_translation d R first s Z).2.2, h₁, h₂, h₃⟩

theorem completed_swap {s' : StepInput A p a B} (h : MirrorInput s s')
    (hscalar : ∀ z, scalarRoot (d.a₂ lam first s') (swapAxes z) =
      scalarRoot (d.a₂ lam first s) z) :
    (completedOps d R first s).SwapPair (completedOps d R first s') := by
  let e := swapEdgeEquiv
  let v := StepSymmetry.swapEquiv
  have hroot {β β' : EdgeCoef} (h : β' = β.swap) :
      conjKernel e e (fun _ => 1) (fun _ => 1) (edgeKer β') = edgeKer β := by
    rw [h]
    funext i j
    change 1 * 1 * β (swapAxes (swapAxes j.1 - swapAxes i.1))
      (1 - (1 - i.2)) (1 - (1 - j.2)) = β (j.1 - i.1) i.2 j.2
    have he (i : Fin 2) : 1 - (1 - i) = i := by fin_cases i <;> decide
    rw [swapAxes_sub, swapAxes_swapAxes, swapAxes_swapAxes, he, he, one_mul, one_mul]
  have hE : inputRoot R first s' = (inputRoot R first s).swap := by
    cases first
    · change R.root s'.κ = (R.root s.κ).swap
      rw [h.form, R.swap _ s.form]
    · funext z i j
      simp [inputRoot, EdgeCoef.swap, edgeScalar, swapAxes_eq_zero,
        show 1 - i = 1 - j ↔ i = j by fin_cases i <;> fin_cases j <;> decide]
  have hE' : R.root s'.κ' = (R.root s.κ').swap := by
    rw [h.next, R.swap _ s.form']
  have hA := conj_tall e (fun _ => 1) (fun _ => one_mul _) R.c₀ (hroot hE)
  have hA' := conj_tall e (fun _ => 1) (fun _ => one_mul _) R.c₀ (hroot hE')
  have hI := hroot ((congrArg (correctedInv (if first then 0 else lam)) h.J_swap).trans
    (correctedInv_swap _ s.J).symm)
  have hI' := hroot ((congrArg (correctedInv lam) h.J'_swap).trans (correctedInv_swap _ s.J').symm)
  have hT : conjKernel e e (fun _ => 1) (fun _ => 1) s'.T = s.T := by
    funext x y
    change 1 * 1 * s'.T (swapEdge x) (swapEdge y) = _
    rw [one_mul, one_mul, h.map]
  have hS : conjKernel v v (fun _ => -1) (fun _ => -1)
      (convKer (scalarRoot (d.a₂ lam first s'))) =
        convKer (scalarRoot (d.a₂ lam first s)) := by
    funext X Y
    change (-1 : ℝ) * (-1) * scalarRoot (d.a₂ lam first s')
      (swapAxes Y - swapAxes X) = _
    rw [← swapAxes_sub, hscalar, neg_mul_neg]
    simp [convKer]
  have hC : conjKernel v e (fun _ => -1) (fun _ => 1) curlKer = curlKer := by
    funext Y e
    change (-1 : ℝ) * 1 * curlKer (swapAxes Y) (swapEdge e) = _
    rw [curl_swap]; ring
  have hF := plaque_factor_conj (lam := lam) d first s e v (fun _ => 1) (fun _ => -1)
    (fun _ => one_mul _) (fun _ => by norm_num) hS hC (hroot h.J'_swap)
  obtain ⟨hm, hn, hp⟩ := map_conjugations (d := d) R first s s' e e v (fun _ => 1) (fun _ => 1)
    (fun _ => -1) (fun _ => one_mul _) (fun _ => one_mul _) hA hA' hI hI' hT hF
  refine ⟨?_, ?_, ?_⟩
  · intro i e f
    have h := moved_of_conj (fun _ => one_mul _) (fun _ => one_mul _) hm (i,e) f
    change (completedOps d R first s').isoM (Sum.inl (i, swapEdge e))
      (f.1, swapEdge f.2) = 1 * 1 * _ at h
    simpa only [one_mul] using h
  · intro h f
    have he := moved_of_conj (fun _ => one_mul _) (fun _ => one_mul _) hn h f
    change (completedOps d R first s').isoN (Sum.inl (h.1, swapEdge h.2))
      (f.1, swapEdge f.2) = 1 * 1 * _ at he
    simpa only [one_mul] using he
  · intro Y f
    have he := moved_of_conj (fun _ => by norm_num) (fun _ => one_mul _) hp Y f
    change (completedOps d R first s').isoN (Sum.inr (swapAxes Y))
      (f.1, swapEdge f.2) = (-1) * 1 * _ at he
    simpa only [mul_one, neg_one_mul] using he

end
end SigmaModel.ObsIsometry

module

public import SigmaModel.Proofs.Step.WindowRetained.PolyMaskJets
public import SigmaModel.Proofs.Step.WindowRetained.PolyFinite
public import SigmaModel.Proofs.Step.WindowRetained.PolyCharge
public import SigmaModel.Proofs.Exp.PolynomialTerms.Grouping
public import SigmaModel.Proofs.Exp.Marginals.Buffers

/-! Retained polynomial graphs on the plane admit a common ordinary jet envelope
proportional to their absolute coefficient charge, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore ExpPolynomialTerms Finset

variable {𝕜 D : Type} [RCLike 𝕜] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {n : ℕ} (X : StepOn 𝕜 n Lattice Lattice) (B : Finset Lattice)
  (V q : D → Config Lattice n) (a : D)

local notation "st" => (fun t => StepState.mk B ∅ (V t) (q t))

/-- The graph cutoff and the template product together have a derivative estimate
weighted by the absolute coefficient charge. -/
theorem poly_graph_charge_jet (hT : X.T = Periods.plane)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (P : Finset Lattice) (hP : P ⊆ B) (x : Lattice)
    (p : ℕ × ℕ) (hp : p.2 ≤ 3) (r : Fin p.2 → Site 0 0 × Site 0 0)
    (he : blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P)
    (R M : ℝ) (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hq : ∀ y ∈ X.sites B, LiftFlatScore.JetAt 8 (fun t => (q t y : Amb n)) a R)
    (hmask : LiftFlatScore.JetAt 8 (fun t => X.graphMask (st t) (X.polyEdges r x)) a M) :
    LiftFlatScore.JetAt 8 (fun t => X.poly p.1 p.2 r *
      X.graphMask (st t) (X.polyEdges r x) *
      polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend (q t))) a
      (2 ^ 8 * M * (7 * 3 ^ 8 * (2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2) ^ 3) *
        charge X.poly p r) := by
  classical
  have hsites := (polynomial_graph_sites X hg hc r x P (le_of_eq he)).trans
    (ExpMarginals.sites_mono X hP)
  have hq' (y : Site 0 0) (hy : y ∈ bondSites (polyGraphOn X.sym r (toPlane (X.T.lift x)))) :
      LiftFlatScore.JetAt 8 (fun t => (X.T.extend (q t) y : Amb n)) a R := by
    rw [hT] at hy
    have he' : toLattice y ∈ X.T.sites (X.polyEdges r x) := by
      rw [ExpPolynomialTerms.poly_sites_eq, hT]
      let _ : DecidableEq Lattice := Classical.decEq _
      exact Finset.mem_image.mpr ⟨y,hy,rfl⟩
    simpa [Periods.extend,hT,Periods.plane] using hq _ (hsites he')
  have H := template_local_path_jet (fun t => X.T.extend (q t)) a R hR X.sym
    (toPlane (X.T.lift x)) hp r hq'
  have h := (hmask.mul H).smul (X.poly p.1 p.2 r)
  have h' : (fun t => X.poly p.1 p.2 r *
      X.graphMask (st t) (X.polyEdges r x) *
      polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend (q t))) =
      fun t => X.poly p.1 p.2 r • (X.graphMask (st t) (X.polyEdges r x) *
        polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend (q t))) := by
    funext t
    simp [mul_assoc]
  rw [h']
  apply h.mono
  simp only [Real.norm_eq_abs, charge]
  have hd := template_disp_budget hp r
  calc
    _ ≤ |X.poly p.1 p.2 r| * (2 ^ 8 * M *
        (3 ^ 8 * (2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2) ^ 3 *
          (7 * displacementProduct r))) := by gcongr
    _ = _ := by ring

/-- Sum a family of admitted graph terms by their grouped absolute charges.
Only finite graph keys occur on the plane, so this step needs no differentiation
of an infinite series of physical paths. -/
theorem grouped_poly_path_jet (hT : X.T = Periods.plane) (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hsym : (false,false,false) ∈ X.sym)
    (P : Finset Lattice) (_hP : P ⊆ B) (o : Lattice)
    (p : ℕ × ℕ) (_hp : p.2 ≤ 3) (A : ℝ)
    (_hA : 0 ≤ A) (hcharge : Summable (charge X.poly p))
    (hterm : ∀ x ∈ X.sites {o}, ∀ r : Fin p.2 → Site 0 0 × Site 0 0,
      blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P →
      LiftFlatScore.JetAt 8 (fun t => X.poly p.1 p.2 r *
        X.graphMask (st t) (X.polyEdges r x) *
          polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend (q t)))
        a (A * charge X.poly p r)) :
    LiftFlatScore.JetAt 8 (fun t => ∑ x ∈ X.sites {o},
      ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P then
          X.poly p.1 p.2 r * X.graphMask (st t) (X.polyEdges r x) *
            polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend (q t)) else 0) a
      (A * grouped X p (o,P)) := by
  classical
  let S (x : Lattice) := (plane_poly_support_finite X hT hg hc hsym x P p.2).toFinset
  have hS (x : Lattice) (r : Fin p.2 → Site 0 0 × Site 0 0) :
      r ∈ S x ↔ blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P :=
    Set.Finite.mem_toFinset _
  let f (x : Lattice) (r : Fin p.2 → Site 0 0 × Site 0 0) (t : D) :=
    X.poly p.1 p.2 r * X.graphMask (st t) (X.polyEdges r x) *
      polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend (q t))
  have he (x : Lattice) (t : D) :
      (∑' r, if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P then
        f x r t else 0) = ∑ r ∈ S x, f x r t := by
    rw [tsum_eq_sum (s := S x) (fun r hr => ite_eq_right (fun h => hr ((hS _ _).mpr h)))]
    apply sum_congr rfl
    intro r hr
    simp [(hS _ _).mp hr]
  change LiftFlatScore.JetAt 8 (fun t => ∑ x ∈ X.sites {o}, ∑' r,
    if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P then f x r t else 0)
    a (A * grouped X p (o,P))
  simp_rw [he]
  have H := LiftFlatScore.JetAt.sum (X.sites {o}) (fun x hx =>
    LiftFlatScore.JetAt.sum (S x) (fun r hr => hterm x hx r ((hS _ _).mp hr)))
  apply H.mono
  rw [grouped_eq X p hcharge (o,P), Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  let _ : DecidableEq (Lattice × Finset Lattice) := Classical.decEq _
  have he' : (∑' r, if key X r x = (o,P) then charge X.poly p r else 0) =
      ∑ r ∈ S x, charge X.poly p r := by
    rw [tsum_eq_sum (s := S x) (fun r hr => ite_eq_right (fun he =>
      hr ((hS x r).mpr (congrArg Prod.snd he))))]
    apply sum_congr rfl
    intro r hr
    have ho := (Tools.step_mem_sites_iff X hg hc {o} x).mp hx
    simp [key, Finset.mem_singleton.mp ho, (hS _ _).mp hr]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ _hA
  apply le_of_eq
  calc
    _ = (∑' r, if key X r x = (o,P) then charge X.poly p r else 0) := he'.symm
    _ = _ := by
      apply tsum_congr
      intro r
      by_cases hr : key X r x = (o,P) <;> simp [hr]

end SigmaModel.WindowRetained

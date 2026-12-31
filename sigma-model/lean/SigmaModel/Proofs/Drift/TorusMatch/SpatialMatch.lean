module

public import SigmaModel.Proofs.Drift.TorusMatch.RegularSpatialBound
public import SigmaModel.Proofs.Drift.TorusMatch.WindowDecay
public import SigmaModel.Proofs.Drift.TorusMatch.CutRadius
public import SigmaModel.Proofs.Drift.TorusMatch.Approximation
import all SigmaModel.Proofs.Drift.TorusMatch.Approximation
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Step.Orders.Proof
import SigmaModel.Proofs.Step.FormalContraction.ScaleBounds
import SigmaModel.Proofs.Tools.GramNorm.Evaluation

/-!
# Spatial folding of the regular formal cumulants, L2238–L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient FormalContraction FormalBoundsEstimates
open StepEvaluation
open scoped Matrix

private theorem input_plane_eq (n : ℕ) (c₀ : ℝ) (sym : Finset (Bool × Bool × Bool))
    (g : StepGrid) (O : StepOps Lattice Lattice) (a : PolyCoef) :
    formalInput n c₀ sym g O a Periods.plane Periods.plane =
      (⟨n,g,Periods.plane,Periods.plane,O,c₀,sym,a⟩ : FormalInput Lattice Lattice) := by
  unfold formalInput
  rw [StepOps.fold_plane]

private theorem field_bound {X Y : Type} {n : ℕ} (e : Amb n) (he : ‖e‖ = 1)
    (v : Y → Amb n) (hv : ∀ y, ‖v y‖ ≤ 1) (a : Leg X Y) :
    ‖legValue e v 0 a‖ ≤ 1 := by
  cases a with
  | pole => simp [legValue,he]
  | out y => exact hv y
  | noise x => simp [legValue]

private theorem unit_eval_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {I : FormalInput X Y} {q N : ℝ} (hq : 0 ≤ q) {F : Gram X Y} (y : Y)
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse q y) N)
    {n : ℕ} (φ : Leg X Y → Amb n) (hφ : ∀ a, ‖φ a‖ ≤ 1) :
    |F.eval φ| ≤ N := by
  have h := Tools.normLe_eval hF φ (fun a => (hφ a).trans
    (anchorWeight_one_le I.grid I.fine I.coarse hq y a))
  exact (Tools.abs_gramEval_le h.1).trans h.2

private theorem cutoff_eval_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {I : FormalInput X Y} {q q' K E : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q')
    {F G : Gram X Y} (y : Y)
    (hF : F.NormLe (anchorWeight I.grid I.fine I.coarse q y) K)
    (hD : (F-G).NormLe (anchorWeight I.grid I.fine I.coarse q' y) E)
    {n : ℕ} (φ : Leg X Y → Amb n) (hφ : ∀ a, ‖φ a‖ ≤ 1) :
    |F.eval φ - G.eval φ| ≤ E :=
  eval_difference_bound hF hD φ
    (fun a => (hφ a).trans (anchorWeight_one_le I.grid I.fine I.coarse hq y a))
    (fun a => (hφ a).trans (anchorWeight_one_le I.grid I.fine I.coarse hq' y a))

private theorem triangle_error {a b x z C E : ℝ}
    (h₁ : |a-x| ≤ E) (h₂ : |x-z| ≤ C) (h₃ : |b-z| ≤ E) :
    |a-b| ≤ 2*E+C := by
  rw [show a-b = (a-x)+(x-z)-(b-z) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [abs_add_le (a-x) (x-z),h₁,h₂,h₃]

/-- Uniform per-origin comparison of the Wick cumulants of a regular
formal input with its exact periodization, at the same tangent readout. -/
theorem spatial_cumulant_match (𝒞 : StepClass) (hValid : 𝒞.IsValid)
    (φ : ℝ → ℝ) (L : ℕ) [NeZero L] (hL : 8 ≤ L)
    (hgrid : (ordinaryGrid φ L).IsRegular 𝒞.A)
    (n : ℕ) (sym : Finset (Bool × Bool × Bool)) (hsym : sym.Nonempty)
    (h N : ℝ) (hh : 0 < h) (hN : 0 ≤ N) (σ : ℕ × ℕ → ℝ)
    (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C₀ : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
        O.IsAdapted 𝒞 (ordinaryGrid φ L) sym κ C₀ ε ε' →
      ∀ (p : PolyCoef), InBox σ (fun _ => N) p →
      ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ y : Lattice, ∀ (e : Amb n), ‖e‖ = 1 →
      ∀ v : Site s s → Amb n, (∀ z, inner ℝ e (v z) = 0) → (∀ z, ‖v z‖ ≤ 1) →
      let I := formalInput n 𝒞.c₀ sym (ordinaryGrid φ L) O p Periods.plane Periods.plane
      let J := formalInput n 𝒞.c₀ sym (ordinaryGrid φ L) O p
        (Periods.square (L*s) (L*s)) (Periods.square s s)
      ∀ j ≤ 5, |(I.lowCoef j y).eval (legValue e (v ∘ (Periods.square s s).proj) 0) -
        (J.lowCoef j ((Periods.square s s).proj y)).eval (legValue e v 0)| ≤
          C*Real.exp (-a*s) := by
  let g := ordinaryGrid φ L
  have hg : g.side = L := rfl
  obtain ⟨c,B,hc,hB,hsmall⟩ := uniform_smallOn 𝒞 hValid g hgrid
  let D := max B N
  have hD : 0 < D := hB.trans_le (le_max_left _ _)
  obtain ⟨q,M,hq,hM,htail⟩ := uniform_tail_data n L 𝒞.c₀ c D
    (fun _ => h) hc hD.le (fun _ => hh)
  obtain ⟨q',E,a',hq',hE,ha',happrox⟩ := uniform_formal_cut 𝒞 hValid
    g hgrid n sym hsym h N hh hN σ hσ
  obtain ⟨K,r,hK,hr,hdecay⟩ := uniform_window_decay n 3000 L hq hc hD.le hM.le
  let V := ((√𝒞.c₀+D)*(4*Real.exp c)*((√𝒞.c₀+D)*(2*Real.exp c)) + D*D)
  have hV : 0 < V := by dsimp [V]; positivity
  obtain ⟨s₀,hs₀⟩ := eventual_covariance_gap L hc hD hV
  let b := max s₀ (32*L)
  let a := min (r/16) (a'/16)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  let C := 2*E+K+2*M*Real.exp (a*b)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,a,hC,ha,?_⟩
  intro O κ C₀ ε ε' hO p hp s _ hs y e he v hv hV'
  dsimp only
  intro j hj
  let T := Periods.square (L*s) (L*s)
  let U := Periods.square s s
  have hTU : T.IsCoarse g U := ObsFold.square_coarse φ L s
  let I := formalInput n 𝒞.c₀ sym g O p Periods.plane Periods.plane
  let J := formalInput n 𝒞.c₀ sym g O p T U
  let R := (s : ℝ)/16
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hS := bound_mono_ops (hsmall O κ C₀ ε ε' hO.regular) (le_max_left B N)
  have hInv := regular_foldInvariant hValid hO.regular T U hTU
  have hSf := fold_smallOn hgrid.lawful T U hTU hInv hc.le hS
  obtain ⟨hp₀,hp',_⟩ := cutPoly_box hh.le hσ hp R
  have hpD := box_mono hp₀ (fun _ _ => le_max_right B N)
  have hpD' := box_mono hp' (fun _ _ => le_max_right B N)
  have hti := htail Lattice Lattice I rfl hg rfl hgrid.lawful hsym
    (FormalContraction.plane_coarse g) (by simpa [I,formalInput,StepOps.fold_plane] using hS) hpD
  have htj := htail _ _ J rfl hg rfl hgrid.lawful hsym hTU hSf hpD
  have hφ := field_bound (X := Lattice) e he (v ∘ U.proj) (fun z => hV' (U.proj z))
  have hφ' := field_bound (X := Site (L*s) (L*s)) e he v hV'
  change |(I.lowCoef j y).eval (legValue e (v ∘ U.proj) 0) -
    (J.lowCoef j (U.proj y)).eval (legValue e v 0)| ≤ _
  by_cases hb : b ≤ s
  · let O' := cutOps g Periods.plane Periods.plane O R
    let p' := cutPoly p R
    let I' : FormalInput Lattice Lattice :=
      ⟨n,g,Periods.plane,Periods.plane,O',𝒞.c₀,sym,p'⟩
    let J' := formalInput n 𝒞.c₀ sym g O' p' T U
    have hInv' := cutOps_invariant hgrid.lawful T U hTU hInv R
    have hS' : O'.SmallOn g Periods.plane Periods.plane c D := cutOps_small hS R
    have hSf' := fold_smallOn hgrid.lawful T U hTU hInv' hc.le hS'
    have hti' := htail Lattice Lattice I' rfl hg rfl hgrid.lawful hsym
      (FormalContraction.plane_coarse g) hS' hpD'
    have htj' := htail _ _ J' rfl hg rfl hgrid.lawful hsym hTU hSf' hpD'
    have hgap := hs₀ s ((le_max_left s₀ (32*L)).trans hb)
    obtain ⟨_,havg,htrace,hwin,hQ⟩ := square_cut_geometry L s hL hs
      ((le_max_right s₀ (32*L)).trans hb)
    have hw' := regular_cut_spatial_bound hO hTU n 3000 p hc hD hR
      (by change 2*(L:ℝ) ≤ R; exact havg) htrace
      (by change 2*(((L:ℝ)+1)*R)+R < ↑(L*s); exact hwin) hQ
      hS hgap y e he v hv hV' j hj (K*Real.exp (-r*R)) (hdecay g hg y R hR)
      hti'.1 htj'.1
    have hdi := (happrox O κ C₀ ε ε' hO.regular p hp Lattice Lattice
      Periods.plane Periods.plane (FormalContraction.plane_coarse g) R hR y).2.2.1 j hj
    have hdj := (happrox O κ C₀ ε ε' hO.regular p hp _ _ T U hTU R hR (U.proj y)).2.2.1 j hj
    rw [input_plane_eq n 𝒞.c₀ sym g O' p'] at hdi
    have heli := cutoff_eval_bound (I := I) hq.le hq'.le y (hti.2 y j hj) hdi _ hφ
    have helj := cutoff_eval_bound (I := J) hq.le hq'.le (U.proj y) (htj.2 _ j hj) hdj _ hφ'
    have htri := triangle_error heli hw' helj
    refine htri.trans ?_
    have hea : Real.exp (-a'*R) ≤ Real.exp (-a*s) := by
      dsimp [R,a]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (min_le_right (r/16) (a'/16)) (Nat.cast_nonneg s)]
    have hra : Real.exp (-r*R) ≤ Real.exp (-a*s) := by
      dsimp [R,a]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left (r/16) (a'/16)) (Nat.cast_nonneg s)]
    calc
      _ ≤ 2*(E*Real.exp (-a*s)) + K*Real.exp (-a*s) := by gcongr
      _ = (2*E+K)*Real.exp (-a*s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        dsimp [C]
        linarith [mul_nonneg (by positivity : 0 ≤ 2*M) (Real.exp_nonneg (a*b))])
        (Real.exp_nonneg _)
  · have hbi := unit_eval_bound (I := I) hq.le y (hti.2 y j hj) _ hφ
    have hbj := unit_eval_bound (I := J) hq.le (U.proj y) (htj.2 _ j hj) _ hφ'
    have hBnd := (abs_sub _ _).trans (add_le_add hbi hbj)
    have hsb : (s : ℝ) ≤ b := by exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hb))
    have hExp : 1 ≤ Real.exp (a*b)*Real.exp (-a*s) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left hsb ha.le]
    calc
      _ ≤ M+M := hBnd
      _ ≤ (2*M)*(Real.exp (a*b)*Real.exp (-a*s)) := by
        exact (show M+M = (2*M)*1 by ring).le.trans
          (mul_le_mul_of_nonneg_left hExp (by positivity))
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        dsimp [C]
        linarith [hE.le,hK.le]

end SigmaModel.DriftTorusMatch


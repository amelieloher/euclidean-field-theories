module

public import SigmaModel.Proofs.Exp.Region.Read

/-!
# Restricted walks for RegionFree (L1463, L1471, L1501–L1505)

All the matrix indices in a retained walk are in the raw placement, and the
window and defect entries at those indices agree in the two regions.
-/

public section

namespace SigmaModel.ExpRegion.ReadContext

open ExpMarginals Bg.Polymer MeasureTheory Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')

include h

theorem freeIn_same {R : Finset G'} (hR : R ⊆ U) :
    X.freeIn sB R = X.freeIn sS R := by
  classical
  ext x
  simp only [StepOn.freeIn,Finset.mem_inter]
  exact and_congr_left fun hx => h.free_iff (sites_mono X hR hx)

theorem window_same {x : G} (hx : x ∈ X.sites U) :
    window X.T.dist (X.free B m) X.range x =
      window X.T.dist (X.free S m) X.range x := by
  classical
  ext z
  simp only [window,Finset.mem_filter]
  refine and_congr_left fun hz => ?_
  apply free_near X h.grid h.coarse h.scale h.region (read_buffer X h.grid h.scale C) hx
  rw [ObsEnergy.dist_symm X.T x z]
  linarith [range_le X,Nat.cast_nonneg (α := ℝ) X.M]

theorem inv_same {x : G} (hx : x ∈ X.sites U) (v : ℝ) (z : G) :
    windowInv X.prec X.T.dist (X.free B m) X.range v z x =
      windowInv X.prec X.T.dist (X.free S m) X.range v z x := by
  classical
  let entry (W : Finset G) : ℝ := if hb : z ∈ W ∧ x ∈ W then
    (Matrix.of fun a b : W => X.prec a b + if a = b then v else 0)⁻¹
      ⟨z,hb.1⟩ ⟨x,hb.2⟩ else 0
  exact congrArg entry (h.window_same hx)

theorem nu_same {x : G} (hx : x ∈ X.sites U) : X.nu B m x = X.nu S m x := by
  unfold StepOn.nu windowLog
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v => by
    dsimp only
    rw [h.inv_same hx v x]

theorem cov_same_v {x y : G} (hx : x ∈ X.sites U) (hy : y ∈ X.sites U) (v : ℝ) :
    windowCov X.prec X.T.dist (X.free B m) X.range v x y =
      windowCov X.prec X.T.dist (X.free S m) X.range v x y := by
  unfold windowCov
  rw [h.inv_same hy v x,h.inv_same hx v y]

omit h in
private theorem cov_far_v (D : Finset G') (v : ℝ) {x y : G}
    (hd : ¬ X.T.dist x y ≤ X.range) :
    windowCov X.prec X.T.dist (X.free D m) X.range v x y = 0 := by
  classical
  unfold windowCov windowInv
  simp [window,hd,ObsEnergy.dist_symm X.T y x]

theorem defect_same {x y : G} (hx : x ∈ X.sites U) (hy : y ∈ X.sites U) (v : ℝ) :
    windowDefect X.prec X.T.dist (X.free B m) X.range v x y =
      windowDefect X.prec X.T.dist (X.free S m) X.range v x y := by
  classical
  have he (z : G) (hz : X.T.dist y z ≤ 2 * X.range) :
      z ∈ X.free B m ↔ z ∈ X.free S m :=
    free_near X h.grid h.coarse h.scale h.region (read_buffer X h.grid h.scale C) hy
      (by linarith [range_le X,Nat.cast_nonneg (α := ℝ) X.M]) m
  have hcov (z : G) (hz : X.T.dist z y ≤ X.range) :
      windowCov X.prec X.T.dist (X.free B m) X.range v z y =
        windowCov X.prec X.T.dist (X.free S m) X.range v z y := by
    have hw : window X.T.dist (X.free B m) X.range z =
        window X.T.dist (X.free S m) X.range z := by
      ext w
      simp only [window,Finset.mem_filter]
      apply and_congr_left
      intro hd
      apply he
      rw [ObsEnergy.dist_symm X.T z y] at hz
      rw [ObsEnergy.dist_symm X.T w z] at hd
      linarith [ObsEnergy.dist_triangle X.T y z w]
    have hinv : windowInv X.prec X.T.dist (X.free B m) X.range v y z =
        windowInv X.prec X.T.dist (X.free S m) X.range v y z := by
      let entry (W : Finset G) : ℝ := if hb : y ∈ W ∧ z ∈ W then
        (Matrix.of fun a b : W => X.prec a b + if a = b then v else 0)⁻¹
          ⟨y,hb.1⟩ ⟨z,hb.2⟩ else 0
      exact congrArg entry hw
    unfold windowCov
    rw [h.inv_same hy v z,hinv]
  unfold windowDefect
  by_cases hb : x ∈ X.free B m ∧ y ∈ X.free B m
  · have hs : x ∈ X.free S m ∧ y ∈ X.free S m :=
      ⟨(h.free_iff hx).mp hb.1,(h.free_iff hy).mp hb.2⟩
    simp only [ite_eq_left hb,ite_eq_left hs]
    congr 1
    calc
      _ = ∑ z ∈ X.free S m, (X.prec x z + if x = z then v else 0) *
          windowCov X.prec X.T.dist (X.free B m) X.range v z y := by
        symm
        apply Finset.sum_subset (free_mono X h.region m)
        intro z hz hzs
        have hn : ¬ X.T.dist z y ≤ X.range := by
          intro hzy
          exact hzs ((he z (by
            rw [ObsEnergy.dist_symm X.T y z]
            linarith [Nat.cast_nonneg (α := ℝ) X.range])).mp hz)
        rw [cov_far_v B v hn,mul_zero]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : X.T.dist z y ≤ X.range
        · rw [hcov z hz]
        · rw [cov_far_v B v hz,cov_far_v S v hz]
  · have hs : ¬ (x ∈ X.free S m ∧ y ∈ X.free S m) :=
      fun h' => hb ⟨(h.free_iff hx).mpr h'.1,(h.free_iff hy).mpr h'.2⟩
    simp only [ite_eq_right hb,ite_eq_right hs]

omit h [AddCommGroup G] in
private theorem dependent_sum_eq {E F : Finset G} (he : E = F) (f : E → ℝ) (g : F → ℝ)
    (hfg : ∀ (x : E) (y : F), x.val = y.val → f x = g y) :
    ∑ x, f x = ∑ y, g y := by
  subst F
  exact Finset.sum_congr rfl fun x _ => hfg x x rfl

/-- A kernel restricted to the finite walk indices. -/
private noncomputable def restrict (E : Finset G) (f : G → G → ℝ) : G → G → ℝ :=
  fun x y => if x ∈ E ∧ y ∈ E then f x y else 0

/-- A vector restricted to the finite walk indices. -/
private noncomputable def restrictVec (E : Finset G) (f : G → Amb n) : G → Amb n :=
  fun x => if x ∈ E then f x else 0

omit h [AddCommGroup G] in
private theorem restrict_eq {E : Finset G} {f g : G → G → ℝ}
    (hh : ∀ x ∈ E, ∀ y ∈ E, f x y = g x y) : restrict E f = restrict E g := by
  funext x y
  unfold restrict
  split
  · rename_i hp
    rw [hh x hp.1 y hp.2]
  · rfl

omit h [AddCommGroup G] in
private theorem restrictVec_eq {E : Finset G} {f g : G → Amb n}
    (hh : ∀ x ∈ E, f x = g x) : restrictVec E f = restrictVec E g := by
  funext x
  unfold restrictVec
  split
  · rename_i hp
    rw [hh x hp]
  · rfl

/-- Evaluate an ordinary walk from its restricted covariance and spin coordinates. -/
private noncomputable def ordinaryAt (E : Finset G) (cov : G → G → ℝ)
    (ξ μ : G → Amb n) (V : Config G' n) (X : StepOn 𝕜 n G G') (j : ℕ)
    (x : E) : ℝ :=
  let A : Matrix E E ℝ := fun x y => X.prec x y
  let T := fun x : E => X.parent V x
  let C : Matrix E E ℝ := fun x y => cov x y
  let N := chordMat A T
  let t := fun z : G → Amb n => tangentTerm X.b A C N T (fun y => z y) j x
  traceTerm C N j x + (t ξ - t μ)

omit h in
private theorem matAt_restrict (s : StepState n G G') (R : Finset G') (j : ℕ)
    (x : X.freeIn s R) :
    X.matAt s R j x = ordinaryAt (X.freeIn s R)
      (restrict (X.freeIn s R) (X.covK s.B s.m))
      (restrictVec (X.freeIn s R) (X.coord s.V s.q))
      (restrictVec (X.freeIn s R) (X.mu s)) s.V X j x := by
  have he : (fun x y : X.freeIn s R =>
      restrict (X.freeIn s R) (X.covK s.B s.m) x y) =
      X.walkC s R := by
    funext x y
    simp [restrict,x.property,y.property,StepOn.walkC]
  have hv (f : G → Amb n) :
      (fun x : X.freeIn s R => restrictVec (X.freeIn s R) f x) = fun x : X.freeIn s R => f x := by
    funext x
    simp [restrictVec,x.property]
  unfold StepOn.matAt ordinaryAt
  dsimp only
  rw [he,hv,hv]
  rfl

theorem matExp_eq {o : G'} {P : Finset G'} {j : Fin 3}
    (hl : StepLabel.term (.mat j) o P 0 ∈ C ∨
      ∃ r : Fin 3, StepLabel.term (.mat j) o P r ∈ C) :
    X.matExp sB j o P = X.matExp sS j o P := by
  have hP : P ⊆ U := by
    intro Y hY
    obtain hl | ⟨r,hl⟩ := hl
    · exact h.place_read hl (by simp [StepOn.place,hY])
    · exact h.place_read hl (by simp [StepOn.place,hY])
  unfold StepOn.matExp StepOn.walkSum
  apply Finset.sum_congr rfl
  intro R hR
  congr 1
  have hRU : R ⊆ U := (Finset.mem_powerset.mp hR).trans hP
  have hE := h.freeIn_same hRU
  apply dependent_sum_eq hE
  intro x y hxy
  have hx (z : G) (hz : z ∈ X.freeIn sB R) : z ∈ X.sites U :=
    sites_mono X hRU (Finset.mem_inter.mp hz).2
  have he (k : ℕ) : X.matAt sB R k x = X.matAt sS R k y := by
    rw [matAt_restrict,matAt_restrict]
    have hC : restrict (X.freeIn sB R) (X.covK B m) =
        restrict (X.freeIn sS R) (X.covK S m) := by
      rw [← hE]
      exact restrict_eq fun a ha b hb => h.cov_eq_read (hx a ha) (hx b hb)
    have hξ : restrictVec (X.freeIn sB R) (X.coord V q) =
        restrictVec (X.freeIn sS R) (X.coord V q') := by
      rw [← hE]
      exact restrictVec_eq fun a ha => h.coord_eq (hx a ha)
    have hμ : restrictVec (X.freeIn sB R) (X.mu sB) =
        restrictVec (X.freeIn sS R) (X.mu sS) := by
      rw [← hE]
      exact restrictVec_eq fun a ha => h.mean_eq (hx a ha)
    rw [hC,hξ,hμ]
    let L (E : Finset G) := if hz : x.val ∈ E then ordinaryAt E
      (restrict (X.freeIn sS R) (X.covK S m))
      (restrictVec (X.freeIn sS R) (X.coord V q'))
      (restrictVec (X.freeIn sS R) (X.mu sS)) V X k ⟨x.val,hz⟩ else 0
    have hh := congrArg L hE
    have hy : x.val ∈ X.freeIn sS R := hE ▸ x.property
    simp only [L,dite_eq_left x.property,dite_eq_left hy] at hh
    rwa [show (⟨x.val,hy⟩ : X.freeIn sS R) = y from Subtype.ext hxy] at hh
  rw [show X.T.blockOf X.g X.T' x = X.T.blockOf X.g X.T' y from congrArg _ hxy]
  split_ifs with ho hj
  · exact tsum_congr fun k => he _
  · exact he _
  · rfl

omit h [AddCommGroup G] in
private theorem walkDiag_congr (E : Finset G) {a b c d : G → G → ℝ}
    (ha : ∀ x ∈ E, ∀ y ∈ E, a x y = c x y)
    (hb : ∀ x ∈ E, ∀ y ∈ E, b x y = d x y) (j : ℕ) (x : G) :
    walkDiag E a b j x = walkDiag E c d j x := by
  have ha' : (Matrix.of fun x y : E => a x y) = Matrix.of fun x y : E => c x y := by
    ext x y
    exact ha x x.property y y.property
  have hb' : (Matrix.of fun x y : E => b x y) = Matrix.of fun x y : E => d x y := by
    ext x y
    exact hb x x.property y y.property
  unfold walkDiag
  rw [ha',hb']

/-- Residual walks, parametrized by the kernels on their finite sets of sites. -/
private noncomputable def residualAt (E : Finset G) (cov defect : ℝ → G → G → ℝ)
    (ξ μ : G → Amb n) (V : Config G' n) (X : StepOn 𝕜 n G G') (x : E) : ℝ :=
  let A : Matrix E E ℝ := fun x y => X.prec x y
  let H := (1 + Matrix.of fun x y : E => defect 0 x y)⁻¹ * A
  let T := fun x : E => X.parent V x
  let C : Matrix E E ℝ := fun x y => cov 0 x y
  let N := chordMat H T
  let N' := chordMat A T
  let t := fun z : G → Amb n =>
    X.b / 2 * ∑ y, (H - A) x y * inner ℝ (z x) (z y) +
      ∑' j, (tangentTerm X.b H C N T (fun y => z y) j x -
        tangentTerm X.b A C N' T (fun y => z y) j x)
  ((n : ℝ) - 1) / 2 *
      ((∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag E kerOne (defect 0) (j + 1) x) +
        ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ),
          walkDiag E (cov v) (fun x y => -defect v x y) (j + 1) x) +
    ∑' j, (traceTerm C N j x - traceTerm C N' j x) +
    (t ξ - t μ)

omit h in
private theorem resAt_restrict (s : StepState n G G') (R : Finset G') (x : X.freeIn s R) :
    X.resAt s R x = residualAt (X.freeIn s R)
      (fun v => restrict (X.freeIn s R)
        (windowCov X.prec X.T.dist (X.free s.B s.m) X.range v))
      (fun v => restrict (X.freeIn s R)
        (windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v))
      (restrictVec (X.freeIn s R) (X.coord s.V s.q))
      (restrictVec (X.freeIn s R) (X.mu s)) s.V X x := by
  let E := X.freeIn s R
  let cov := fun v => windowCov X.prec X.T.dist (X.free s.B s.m) X.range v
  let defect := fun v => windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v
  have hc : (fun x y : E => restrict E (cov 0) x y) = X.walkC s R := by
    funext x y
    simp [restrict,cov,E,StepOn.walkC,StepOn.covK]
  have hd : (Matrix.of fun x y : E => restrict E (defect 0) x y) =
      Matrix.of fun x y : E => defect 0 x y := by
    ext x y
    simp [restrict]
  have hdiag₁ (j : ℕ) :
      walkDiag E kerOne (restrict E (defect 0)) j x = walkDiag E kerOne (defect 0) j x :=
    walkDiag_congr E (fun _ _ _ _ => rfl)
      (fun a ha b hb => by simp [restrict,ha,hb]) j x
  have hdiag₂ (j : ℕ) (v : ℝ) :
      walkDiag E (restrict E (cov v)) (fun x y => -restrict E (defect v) x y) j x =
        walkDiag E (cov v) (fun x y => -defect v x y) j x :=
    walkDiag_congr E (fun a ha b hb => by simp [restrict,ha,hb])
      (fun a ha b hb => by simp [restrict,ha,hb]) j x
  change _ = residualAt E (fun v => restrict E (cov v))
    (fun v => restrict E (defect v)) (restrictVec E (X.coord s.V s.q))
    (restrictVec E (X.mu s)) s.V X x
  unfold residualAt
  dsimp only
  rw [hc,hd]
  have hv' (f : G → Amb n) (y : E) : restrictVec E f y = f y := by
    simp [restrictVec]
  simp only [hdiag₁,hdiag₂,hv']
  unfold StepOn.resAt StepOn.walkH
  rfl

theorem resExp_eq {o : G'} {P : Finset G'} {r : Fin 3}
    (hl : StepLabel.term .res o P r ∈ C) :
    X.resExp sB o P = X.resExp sS o P := by
  have hP : P ⊆ U := fun Y hY => h.place_read hl (by simp [StepOn.place,hY])
  unfold StepOn.resExp StepOn.walkSum
  apply Finset.sum_congr rfl
  intro R hR
  congr 1
  have hRU : R ⊆ U := (Finset.mem_powerset.mp hR).trans hP
  have hE := h.freeIn_same hRU
  apply dependent_sum_eq hE
  intro x y hxy
  have hx (z : G) (hz : z ∈ X.freeIn sB R) : z ∈ X.sites U :=
    sites_mono X hRU (Finset.mem_inter.mp hz).2
  rw [show X.T.blockOf X.g X.T' x = X.T.blockOf X.g X.T' y from congrArg _ hxy]
  split
  · rw [resAt_restrict,resAt_restrict]
    let cov (D : Finset G') (v : ℝ) :=
      windowCov X.prec X.T.dist (X.free D m) X.range v
    let defect (D : Finset G') (v : ℝ) :=
      windowDefect X.prec X.T.dist (X.free D m) X.range v
    have hC : (fun v => restrict (X.freeIn sB R) (cov B v)) =
        fun v => restrict (X.freeIn sS R) (cov S v) := by
      rw [← hE]
      funext v
      exact restrict_eq fun a ha b hb => h.cov_same_v (hx a ha) (hx b hb) v
    have hD : (fun v => restrict (X.freeIn sB R) (defect B v)) =
        fun v => restrict (X.freeIn sS R) (defect S v) := by
      rw [← hE]
      funext v
      exact restrict_eq fun a ha b hb => h.defect_same (hx a ha) (hx b hb) v
    have hξ : restrictVec (X.freeIn sB R) (X.coord V q) =
        restrictVec (X.freeIn sS R) (X.coord V q') := by
      rw [← hE]
      exact restrictVec_eq fun a ha => h.coord_eq (hx a ha)
    have hμ : restrictVec (X.freeIn sB R) (X.mu sB) =
        restrictVec (X.freeIn sS R) (X.mu sS) := by
      rw [← hE]
      exact restrictVec_eq fun a ha => h.mean_eq (hx a ha)
    change residualAt (X.freeIn sB R) (fun v => restrict (X.freeIn sB R) (cov B v))
      (fun v => restrict (X.freeIn sB R) (defect B v))
      (restrictVec (X.freeIn sB R) (X.coord V q)) (restrictVec (X.freeIn sB R) (X.mu sB))
      V X x = _
    rw [hC,hD,hξ,hμ]
    let L (E : Finset G) := if hz : x.val ∈ E then residualAt E
      (fun v => restrict (X.freeIn sS R) (cov S v))
      (fun v => restrict (X.freeIn sS R) (defect S v))
      (restrictVec (X.freeIn sS R) (X.coord V q'))
      (restrictVec (X.freeIn sS R) (X.mu sS)) V X ⟨x.val,hz⟩ else 0
    have hh := congrArg L hE
    have hy : x.val ∈ X.freeIn sS R := hE ▸ x.property
    simp only [L,dite_eq_left x.property,dite_eq_left hy] at hh
    rwa [show (⟨x.val,hy⟩ : X.freeIn sS R) = y from Subtype.ext hxy] at hh
  · rfl

end SigmaModel.ExpRegion.ReadContext



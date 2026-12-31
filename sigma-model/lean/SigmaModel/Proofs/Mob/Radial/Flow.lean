module

public import SigmaModel.Proofs.Mob.Radial.LocalContraction
public import SigmaModel.Proofs.Mob.Radial.ShiftTest
public import SigmaModel.Proofs.Mob.Radial.Cells

/-!
# Centered prediction at the common output centre
L5244–L5256. The local prediction is performed at each child and the
normalized reference and centered remainder are averaged at the parent.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinPredictionBounds MobRadialTranslation

/-- The centre of the window about zero. -/
@[expose] def origin (b : ℝ) : spinWindow 0 (spinRadius 1 b) :=
  ⟨0, spinWindow_centre _ _⟩

/-- The parent test predicted from a particular child's translated centered test. -/
@[expose] noncomputable def childPrediction {n L : ℕ} [NeZero L]
    {b b' : ℝ} (D : SpinAuxiliary L (spinRadius 1 b) n) (g : StepGrid)
    (R : (spinWindow 0 (spinRadius 1 b) → Amb n) → Tensor n 1)
    (x : Lattice) (q : Config (spinWindow 0 (spinRadius 1 b')) n) : Tensor n 1 :=
  D.predictOn g x (origin b') (fun u : spinWindow x (spinRadius 1 b) → Amb n =>
    spinChordCutoff (descendingCutoff 1 2) b u • R (fun y => u ⟨y.1+x, by
      have h := y.2
      simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply,
        Pi.zero_apply] at h ⊢
      intro i
      have := h i
      omega⟩)) q

/-- The common centered test after one full ordinary-grid step. -/
theorem contract_children (hCon : SpinCentredContraction.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (F : FormClass) (c C : ℝ) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ J : ℝ, 1 ≤ J ∧
      ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
      ∀ (K A : ℝ), 0 < K → 0 ≤ A →
      ∃ C' b₀ : ℝ, 0 < C' ∧ 1 < b₀ ∧
      ∀ (b b' : ℝ), b₀ ≤ b → b₀ ≤ b' → |b'-b| ≤ K →
      ∀ (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
        SpinStepChart φ Ag F c C b σpoly C_L A₀ d D O →
      ∀ N : ℝ, 0 ≤ N →
      ∀ (R : CenteredTest (n := n) (l := 1) (origin b) b J N)
        (V : ReferenceTest (n := n) (l := 1) (S := spinWindow 0 (spinRadius 1 b')) A
          (fun y => A * spinDecay (euclNorm (y.1-0)))),
      ∃ (a : ℝ) (R' : CenteredTest (n := n) (l := 1) (origin b') b' J (N/2)),
        |a| ≤ C'*N ∧ ∀ q : Config (spinWindow 0 (spinRadius 1 b')) n,
          spinGood b' 3 q →
          spinCellMean L 0 none (fun x => childPrediction D (ordinaryGrid φ L) R.val x q) =
            a • V.val (ambientConfig q) + R'.val (ambientConfig q) := by
  obtain ⟨L₀,hL₀,h⟩ := local_contraction hCon n hn φ hφ Ag F c C hc hC
  refine ⟨L₀,hL₀,fun L _ hL => ?_⟩
  obtain ⟨J,hJ,h⟩ := h L hL
  refine ⟨J,hJ,fun σpoly C_L A₀ d hCL hA₀ K A hK hA => ?_⟩
  obtain ⟨C',b₀,hC',hb₀,h⟩ := h σpoly C_L A₀ d hCL hA₀ K A hK hA
  refine ⟨C',b₀,hC',hb₀,?_⟩
  intro b b' hb hb' hdiff D O hD N hN R V
  let g := ordinaryGrid φ L
  let S := spinDescendants L 0 none
  have hs : S.card = L^2 := by simp [S, SpinMeanProof.descendants_card]
  have hout (x : S) : g.index x.1 = 0 := by
    have h := SpinMeanProof.descendant_ancestor (φ := φ) (k := 0) (m := 1)
      (Y := 0) (x := x.1) (line := none) (NeZero.pos L) (by
        have hx := x.2
        change x.1 ∈ spinDescendants L 0 none at hx
        convert hx using 1
        exact congrArg (fun d => spinDescendants d 0 none) (pow_one L))
    simpa [ancestor] using h
  have hlocal (x : S) :
      ∃ (a : ℝ) (R' : CenteredTest (n := n) (l := 1) (origin b') b' J (N/2)),
        |a| ≤ C'*N ∧ ∀ q : Config (spinWindow 0 (spinRadius 1 b')) n,
          spinGood b' 3 q →
          childPrediction D g R.val x.1 q =
            a • V.val (ambientConfig q) + R'.val (ambientConfig q) := by
    have hshift : (0 : Lattice) + x.1 = x.1 := zero_add _
    let x₀ : spinWindow x.1 (spinRadius 1 b) := ⟨x.1,spinWindow_centre _ _⟩
    have hcast : ∃ U : CenteredTest (n := n) (l := 1) x₀ b J N,
        ∀ u, U.val u = R.val (fun y => u ⟨y.1+x.1, by
          have hy := y.2
          simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply,
            Pi.zero_apply] at hy ⊢
          intro i
          have := hy i
          omega⟩) := by
      have H : ∀ z : Lattice, (hz : z = 0+x.1) →
          ∃ U : CenteredTest (n := n) (l := 1) (⟨z,spinWindow_centre _ _⟩ :
            spinWindow z (spinRadius 1 b)) b J N,
          ∀ u, U.val u = R.val (fun y => u ⟨y.1+x.1, by
            subst z
            exact (windowShift 0 x.1 _ y).2⟩) := by
        intro z hz
        subst z
        refine ⟨R.shift (by omega) _ x.1,fun u => ?_⟩
        rw [CenteredTest.shift_val]
        rfl
      exact H _ hshift.symm
    obtain ⟨U,hU⟩ := hcast
    have HH : ∀ z : Lattice, z = g.index x.1 →
        ∀ (V₀ : ReferenceTest (n := n) (l := 1) (S := spinWindow z (spinRadius 1 b')) A
          (fun y => A * spinDecay (euclNorm (y.1-z)))),
        ∃ (a : ℝ) (R' : CenteredTest (n := n) (l := 1)
          (⟨z,spinWindow_centre _ _⟩ : spinWindow z (spinRadius 1 b')) b' J (N/2)),
          |a| ≤ C'*N ∧ ∀ q : Config (spinWindow z (spinRadius 1 b')) n,
          spinGood b' 3 q →
          D.predictOn g x.1 (⟨z,spinWindow_centre _ _⟩ : spinWindow z (spinRadius 1 b'))
            (fun u => spinChordCutoff (descendingCutoff 1 2) b u • U.val u) q =
              a • V₀.val (ambientConfig q) + R'.val (ambientConfig q) := by
      intro z hz V₀
      subst z
      exact h b b' hb hb' hdiff D O hD x.1 x₀ ⟨_,spinWindow_centre _ _⟩
        rfl rfl N hN U V₀
    obtain ⟨a,R',ha,hR'⟩ := HH 0 (hout x).symm V
    refine ⟨a,R',ha,fun q hq => ?_⟩
    rw [← hR' q hq]
    unfold childPrediction
    congr 1
    funext u
    rw [hU]
  obtain ⟨a,R',ha,hR'⟩ := average_step (by omega) (origin b') (show 0 ≤ N/2 by positivity)
    (show 0 ≤ C'*N by positivity) V.val Finset.univ
    (fun x : S => childPrediction D g R.val x.1) hlocal
  refine ⟨a,R',ha,fun q hq => ?_⟩
  unfold spinCellMean
  dsimp only
  change (S.card : ℝ)⁻¹ • ∑ x ∈ S, childPrediction D g R.val x q = _
  rw [← Finset.sum_coe_sort S (fun x => childPrediction D g R.val x q)]
  simpa only [Finset.card_univ, Fintype.card_coe] using hR' q hq

/-- Iterate the centered continuations on any finite interval of eligible levels. -/
theorem centered_family {n L h : ℕ} [NeZero L] {φ : ℝ → ℝ} {b : ℕ → ℝ}
    {J d C A : ℝ} (_hd : 0 ≤ d)
    (D : ∀ m, SpinAuxiliary L (spinRadius 1 (b m)) n)
    (V : ∀ m, m ≤ h → ReferenceTest (n := n) (l := 1)
      (S := spinWindow 0 (spinRadius 1 (b m))) A
      (fun y => A * spinDecay (euclNorm (y.1-0))))
    (R₀ : CenteredTest (n := n) (l := 1) (origin (b 0)) (b 0) J d)
    (hstep : ∀ m (hm : m < h), ∀ R : CenteredTest (n := n) (l := 1) (origin (b m)) (b m) J
      (d / (2:ℝ)^m),
      ∃ (a : ℝ) (R' : CenteredTest (n := n) (l := 1) (origin (b (m+1))) (b (m+1)) J
        (d / (2:ℝ)^(m+1))),
      |a| ≤ C * (d/(2:ℝ)^m) ∧ ∀ q : Config (spinWindow 0 (spinRadius 1 (b (m+1)))) n,
      spinGood (b (m+1)) 3 q →
        spinCellMean L 0 none (fun x => childPrediction (D m) (ordinaryGrid φ L) R.val x q) =
          a • (V (m+1) (by omega)).val (ambientConfig q) + R'.val (ambientConfig q)) :
    ∃ (R : ∀ m, CenteredTest (n := n) (l := 1) (origin (b m)) (b m) J (d/(2:ℝ)^m))
      (a : ℕ → ℝ), (R 0).val = R₀.val ∧
      ∀ m (hm : m < h), |a (m+1)| ≤ C * (d/(2:ℝ)^m) ∧
        ∀ q : Config (spinWindow 0 (spinRadius 1 (b (m+1)))) n,
        spinGood (b (m+1)) 3 q →
          spinCellMean L 0 none (fun x => childPrediction (D m) (ordinaryGrid φ L) (R m).val x q) =
            a (m+1) • (V (m+1) (by omega)).val (ambientConfig q) +
              (R (m+1)).val (ambientConfig q) := by
  classical
  let zeroTest (m : ℕ) : CenteredTest (n := n) (l := 1) (origin (b m)) (b m) J
      (d/(2:ℝ)^m) :=
    ⟨0,⟨Set.univ,isOpen_univ,contDiff_const.contDiffOn,fun _ _ => Set.mem_univ _⟩,
      ⟨fun _ => (symTraceless n 1).zero_mem,fun g _ => by
        change 0 = SpinContraction.tensorRotationIsometry g 0
        rw [map_zero]⟩,
      fun _ => rfl, by simp [spinSemi], by
        have heq : spinParallel (origin (b m))
            (0 : (spinWindow 0 (spinRadius 1 (b m)) → Amb n) → Tensor n 1) = 0 := by
          funext q
          simp [spinParallel]
        rw [heq]
        simp [spinSemi]⟩
  let next m (R : CenteredTest (n := n) (l := 1) (origin (b m)) (b m) J (d/(2:ℝ)^m)) :
      ℝ × CenteredTest (n := n) (l := 1) (origin (b (m+1))) (b (m+1)) J (d/(2:ℝ)^(m+1)) :=
    if hm : m < h then ⟨Classical.choose (hstep m hm R),
      Classical.choose (Classical.choose_spec (hstep m hm R))⟩ else ⟨0,zeroTest _⟩
  let R : ∀ m, CenteredTest (n := n) (l := 1) (origin (b m)) (b m) J (d/(2:ℝ)^m) :=
    fun m => Nat.rec
      ⟨R₀.val,R₀.near,R₀.equiv,R₀.aligned,
        by simpa only [pow_zero,div_one] using R₀.full,
        by simpa only [pow_zero,div_one] using R₀.parallel⟩
      (fun m R => (next m R).2) m
  let a : ℕ → ℝ := fun m => Nat.casesOn m 0 (fun m => (next m (R m)).1)
  refine ⟨R,a,?_,fun m hm => ?_⟩
  · rfl
  · have hh := Classical.choose_spec (Classical.choose_spec (hstep m hm (R m)))
    change |(next m (R m)).1| ≤ _ ∧ ∀ q, _ →
      _ = (next m (R m)).1 • _ + (next m (R m)).2.val _
    simpa only [next,dite_eq_left hm] using hh

end SigmaModel.MobRadialBounds

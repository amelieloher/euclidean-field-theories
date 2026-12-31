module

public import SigmaModel.Proofs.Count.TransferSmooth.LocalJet
public import SigmaModel.Proofs.Count.TransferSmooth.Graph
public import SigmaModel.Proofs.Tools.JetLe.Algebra
public import SigmaModel.Proofs.Exp.CentreMean.Jets

/-! # Jets of the finite polynomial and kinetic basis (L7005–L7021, L7073–L7077). -/

public section

namespace SigmaModel.CountTransfer

open LocSiteSums

variable {n : ℕ}

private noncomputable def affineBasis (q : Fin 3 → Amb n) : ℂ :=
  (((‖tang (q 0) (q 1)‖ ^ 2 + ‖tang (q 0) (q 2)‖ ^ 2) / 4 : ℝ) : ℂ)

private theorem tang_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f g : D → Amb n} {r : WithTop ℕ∞} (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
    ContDiff ℝ r (fun x => tang (f x) (g x)) := by
  unfold tang
  exact hg.sub ((hf.inner ℝ hg).smul hf)

private theorem affineBasis_smooth (r : ℕ) : ContDiff ℝ r (affineBasis (n := n)) := by
  unfold affineBasis
  apply Complex.ofRealCLM.contDiff.comp
  exact (((tang_smooth (contDiff_apply ℝ _ 0) (contDiff_apply ℝ _ 1)).norm_sq ℝ).add
    ((tang_smooth (contDiff_apply ℝ _ 0) (contDiff_apply ℝ _ 2)).norm_sq ℝ)).div_const 4

/-- Axis counterterms, evaluated periodically at any output anchor. -/
noncomputable def axisSquareOn {G : Type} [AddCommGroup G] (T : Periods G)
    (μ : Fin 2) (Y : G) (q : Config G n) : ℂ :=
  affineBasis fun j : Fin 3 => (q (![Y, Y + T.step μ, Y - T.step μ] j) : Amb n)

/-- This expression is the pullback used by the literal fold. -/
theorem axisSquare_fold {G : Type} [AddCommGroup G] (T : Periods G)
    (μ : Fin 2) (Y : G) (q : Config G n) :
    (axisSquare μ (T.lift Y) (fun x => q (T.proj x)) : ℂ) = axisSquareOn T μ Y q := by
  have hn : toLattice (-step 0 0 μ) = -unitStep μ := by
    fin_cases μ <;> ext j <;> fin_cases j <;> decide
  simp [axisSquare, tangAt, axisSquareOn, affineBasis, Periods.extend, Periods.plane,
    toLattice_toPlane, toLattice_add, toLattice_step, sub_eq_add_neg, hn, Periods.step,
    T.proj_lift]

/-- At fixed positive scale the axis counterterms have one common jet bound on all graph keys. -/
theorem axisSquareOn_jet (n r : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] (T : Periods G) (μ : Fin 2)
      (Y : G) (E : Finset (EdgeOf G)),
      T.JetLe r u Y E (axisSquareOn (n := n) T μ Y) C := by
  obtain ⟨K, hK, hjet⟩ := ambient_jetLe r (affineBasis (n := n)) (affineBasis_smooth r)
  let C := (r + 1 : ℝ) * K * (max 1 ((r : ℝ) * (u * 2 ^ 8))) ^ r
  refine ⟨C, by positivity, ?_⟩
  intro G _ T μ Y E
  let read : Fin 3 → G := ![Y, Y + T.step μ, Y - T.step μ]
  have hd (j : Fin 3) : T.graphDist (read j) Y ≤ 1 := by
    fin_cases j
    · simp [read, ObsLoads.graphDist_self]
    · change T.graphDist (Y + T.step μ) Y ≤ 1
      rw [ObsLoads.graphDist_symm, ← ObsLoads.stepNorm_unit μ]
      exact ObsLoads.graphDist_le T (z := unitStep μ) (by simp [Periods.step])
    · change T.graphDist (Y - T.step μ) Y ≤ 1
      rw [← ObsLoads.stepNorm_unit μ]
      exact ObsLoads.graphDist_le T (z := unitStep μ) (by simp [Periods.step])
  apply hjet T read u (u * 2 ^ 8) Y E (by positivity)
  intro j
  gcongr
  have h := hd j
  exact_mod_cast (show 1 + T.graphDist (read j) Y ≤ 2 by omega)

abbrev PolyRead (k : ℕ) := Option ((Bool × Bool × Bool) × Fin k × Bool)

noncomputable def productBasis (sym : Finset (Bool × Bool × Bool)) {k : ℕ}
    (q : PolyRead k → Amb n) : ℂ :=
  (((∑ g ∈ sym, ∏ i : Fin k,
      inner ℝ (tang (q none) (q (some (g, i, false))))
        (tang (q none) (q (some (g, i, true))))) / sym.card : ℝ) : ℂ)

private theorem productBasis_smooth (sym : Finset (Bool × Bool × Bool)) (k r : ℕ) :
    ContDiff ℝ r (productBasis (n := n) (k := k) sym) := by
  unfold productBasis
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.div_const
  apply ContDiff.sum
  intro g hg
  apply contDiff_prod
  intro i hi
  exact (tang_smooth (contDiff_apply ℝ _ none) (contDiff_apply ℝ _ (some (g, i, false)))).inner ℝ
    (tang_smooth (contDiff_apply ℝ _ none) (contDiff_apply ℝ _ (some (g, i, true))))

def polyRead (Y : Lattice) {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
    PolyRead k → Lattice
  | none => Y
  | some (g, i, b) => Y + toLattice (sqMap g (if b then (r i).2 else (r i).1))

/-- The product part of a polynomial term is exactly a fixed smooth ambient read. -/
theorem productBasis_eq (sym : Finset (Bool × Bool × Bool)) {k : ℕ}
    (Y : Lattice) (r : Fin k → Site 0 0 × Site 0 0) (q : Config Lattice n) :
    productBasis sym (fun j => (q (polyRead Y r j) : Amb n)) =
      (((∑ g ∈ sym, ∏ i : Fin k,
        inner ℝ (tangAt (Periods.plane.extend q) (toPlane Y) (toPlane Y + sqMap g (r i).1))
          (tangAt (Periods.plane.extend q) (toPlane Y) (toPlane Y + sqMap g (r i).2))) /
        sym.card : ℝ) : ℂ) := by
  simp [productBasis, polyRead, tangAt, Periods.extend, Periods.plane,
    toLattice_toPlane, toLattice_add]

/-- Bounded graph distance gives a uniform polynomial-product budget, before affine subtraction. -/
theorem productBasis_jet (n k r : ℕ) (sym : Finset (Bool × Bool × Bool)) (u : ℝ) (hu : 0 < u)
    (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (Y : Lattice) (a : Fin k → Site 0 0 × Site 0 0)
      (E : Finset (EdgeOf Lattice)),
      (∀ j, Periods.plane.graphDist (polyRead Y a j) Y ≤ D) →
      Periods.plane.JetLe r u Y E
        (fun q : Config Lattice n => productBasis sym (fun j => (q (polyRead Y a j) : Amb n)))
        C := by
  obtain ⟨K, hK, hjet⟩ := ambient_jetLe r (productBasis (n := n) (k := k) sym)
    (productBasis_smooth sym k r)
  let B := u * (1 + (D : ℝ)) ^ 8
  refine ⟨(r + 1) * K * (max 1 ((r : ℝ) * B)) ^ r, by positivity, ?_⟩
  intro Y a E hd
  apply hjet Periods.plane (polyRead Y a) u B Y E (by positivity)
  dsimp [B]
  intro j
  gcongr
  exact_mod_cast hd j

private theorem sqMap_stepNorm (g : Bool × Bool × Bool) (v : Site 0 0) :
    stepNorm (toLattice (sqMap g v)) = stepNorm (toLattice v) := by
  have hn (x : ZMod 0) : Int.natAbs (-x) = Int.natAbs x := Int.natAbs_neg (x : ℤ)
  obtain ⟨a,b,c⟩ := g
  cases a <;> cases b <;> cases c <;>
    simp [sqMap, stepNorm, toLattice, coordInt, hn, Nat.add_comm]

private theorem polyRead_dist {k : ℕ} (Y : Lattice) (a : Fin k → Site 0 0 × Site 0 0)
    {D : ℕ} (hd : ∀ i, stepNorm (toLattice (a i).1) ≤ D ∧
      stepNorm (toLattice (a i).2) ≤ D) :
    ∀ j, Periods.plane.graphDist (polyRead Y a j) Y ≤ D := by
  intro j
  cases j with
  | none => simp [polyRead, ObsLoads.graphDist_self]
  | some j =>
    rcases j with ⟨g,i,b⟩
    cases b
    · simp only [polyRead, Bool.false_eq_true, ite_false]
      rw [ObsLoads.graphDist_symm]
      refine (ObsLoads.graphDist_le Periods.plane (z := toLattice (sqMap g (a i).1))
        (by simp [Periods.plane])).trans ?_
      rw [sqMap_stepNorm]
      exact (hd i).1
    · simp only [polyRead, ite_true]
      rw [ObsLoads.graphDist_symm]
      refine (ObsLoads.graphDist_le Periods.plane (z := toLattice (sqMap g (a i).2))
        (by simp [Periods.plane])).trans ?_
      rw [sqMap_stepNorm]
      exact (hd i).2

private theorem dispInner_le {D : ℕ} (r s : Site 0 0)
    (hr : stepNorm (toLattice r) ≤ D) (hs : stepNorm (toLattice s) ≤ D) :
    |dispInner r s| ≤ 2 * (D : ℝ) ^ 2 := by
  have hcoord (x : Site 0 0) (hx : stepNorm (toLattice x) ≤ D) :
      |(coordInt x.1 : ℝ)| ≤ D ∧ |(coordInt x.2 : ℝ)| ≤ D := by
    simp only [stepNorm, toLattice, Matrix.cons_val_zero, Matrix.cons_val_one] at hx
    constructor <;> rw [← Int.cast_abs, ← Nat.cast_natAbs] <;> exact_mod_cast (by omega : _ ≤ D)
  obtain ⟨hr₁, hr₂⟩ := hcoord r hr
  obtain ⟨hs₁, hs₂⟩ := hcoord s hs
  unfold dispInner
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hr₁ hs₁ (abs_nonneg _) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul hr₂ hs₂ (abs_nonneg _) (Nat.cast_nonneg _)
  linarith

private theorem unitSquare_axis_sum (Y : Lattice) (q : Config Lattice n) :
    (unitSquare (Periods.plane.extend q) (toPlane Y) : ℂ) =
      ∑ μ : Fin 2, axisSquareOn Periods.plane μ Y q := by
  have h (μ : Fin 2) : (axisSquare μ Y q : ℂ) = axisSquareOn Periods.plane μ Y q :=
    axisSquare_fold Periods.plane μ Y q
  simp_rw [← h]
  unfold unitSquare axisSquare
  push_cast
  rw [Finset.sum_div]

theorem axisSquareOn_smooth {G : Type} [AddCommGroup G] (T : Periods G)
    (μ : Fin 2) (Y : G) {m r : ℕ} (A : Fin m → G → Skew n) (q : Config G n) :
    ContDiffAt ℝ r (fun z => axisSquareOn T μ Y (rotateSpins A z q)) 0 := by
  unfold axisSquareOn
  exact ((affineBasis_smooth r).comp (contDiff_pi.mpr fun j =>
    (ExpCentreMean.rotatedSpin_smooth A q _).of_le (by simp))).contDiffAt

private theorem productBasis_rotation_smooth (sym : Finset (Bool × Bool × Bool))
    {k : ℕ} (Y : Lattice) (a : Fin k → Site 0 0 × Site 0 0)
    {m r : ℕ} (A : Fin m → Lattice → Skew n) (q : Config Lattice n) :
    ContDiffAt ℝ r
      (fun z => productBasis sym (fun j => (rotateSpins A z q (polyRead Y a j) : Amb n))) 0 :=
  ((productBasis_smooth sym k r).comp (contDiff_pi.mpr fun j =>
    (ExpCentreMean.rotatedSpin_smooth A q (polyRead Y a j)).of_le (by simp))).contDiffAt

private theorem polyTerm_eq (sym : Finset (Bool × Bool × Bool)) {k : ℕ}
    (Y : Lattice) (a : Fin k → Site 0 0 × Site 0 0) (q : Config Lattice n) :
    (polyTermOn sym a (toPlane Y) (Periods.plane.extend q) : ℂ) =
      productBasis sym (fun j => (q (polyRead Y a j) : Amb n)) -
      (if k = 1 then ((∑ i, dispInner (a i).1 (a i).2 : ℝ) : ℂ) else 0) *
        ∑ μ : Fin 2, axisSquareOn Periods.plane μ Y q := by
  rw [productBasis_eq, ← unitSquare_axis_sum]
  unfold polyTermOn
  split_ifs <;> push_cast <;> ring

/-- Every individual polynomial has uniform rotation jets at bounded displacements. -/
theorem polyTerm_jet (n k r : ℕ) (sym : Finset (Bool × Bool × Bool)) (u : ℝ) (hu : 0 < u)
    (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (Y : Lattice) (a : Fin k → Site 0 0 × Site 0 0)
      (E : Finset (EdgeOf Lattice)),
      (∀ i, stepNorm (toLattice (a i).1) ≤ D ∧ stepNorm (toLattice (a i).2) ≤ D) →
      Periods.plane.JetLe r u Y E
        (fun q : Config Lattice n => (polyTermOn sym a (toPlane Y) (Periods.plane.extend q) : ℂ))
        C := by
  obtain ⟨C₁, hC₁, hprod⟩ := productBasis_jet n k r sym u hu D
  obtain ⟨C₂, hC₂, haxis⟩ := axisSquareOn_jet n r u hu
  refine ⟨C₁ + (k * (2 * (D : ℝ)^2)) * (2 * C₂), by positivity, ?_⟩
  intro Y a E hd
  let c : ℂ := if k = 1 then ((∑ i, dispInner (a i).1 (a i).2 : ℝ) : ℂ) else 0
  have hc : ‖c‖ ≤ k * (2 * (D : ℝ)^2) := by
    unfold c
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin k, 2 * (D : ℝ)^2 := Finset.sum_le_sum fun i _ =>
          dispInner_le _ _ (hd i).1 (hd i).2
        _ = _ := by simp
    · simp; positivity
  have h₁ := hprod Y a E (polyRead_dist Y a hd)
  have h₂ := Tools.jetLe_sum Finset.univ
    (fun μ _ => haxis Periods.plane μ Y E)
    (fun μ _ q _ m A => axisSquareOn_smooth Periods.plane μ Y A q)
  have h₂' := Tools.jetLe_const_mul (-c) h₂
    (fun q _ m A => ContDiffAt.sum fun μ _ => axisSquareOn_smooth Periods.plane μ Y A q)
  have h := Tools.jetLe_add h₁ h₂'
    (fun q _ m A => productBasis_rotation_smooth sym Y a A q)
    (fun q _ m A => contDiffAt_const.mul
      (ContDiffAt.sum fun μ _ => axisSquareOn_smooth Periods.plane μ Y A q))
  have hfun : (fun q : Config Lattice n => (polyTermOn sym a (toPlane Y)
        (Periods.plane.extend q) : ℂ)) =
      fun q => productBasis sym (fun j => (q (polyRead Y a j) : Amb n)) +
        (-c) * ∑ μ : Fin 2, axisSquareOn Periods.plane μ Y q := by
    funext q
    rw [polyTerm_eq]
    simp [c, sub_eq_add_neg]
  rw [hfun]
  apply Tools.jetLe_mono h
  simpa [Finset.sum_const, norm_neg, nsmul_eq_mul] using
    add_le_add_left (mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * C₂ by positivity)) C₁

/-- Smoothness of individual polynomial terms along arbitrary finite rotation tests. -/
theorem polyTerm_rotation_smooth (sym : Finset (Bool × Bool × Bool))
    {k : ℕ} (Y : Lattice) (a : Fin k → Site 0 0 × Site 0 0)
    {m r : ℕ} (A : Fin m → Lattice → Skew n) (q : Config Lattice n) :
    ContDiffAt ℝ r (fun z => (polyTermOn sym a (toPlane Y)
      (Periods.plane.extend (rotateSpins A z q)) : ℂ)) 0 := by
  simp_rw [polyTerm_eq]
  exact (productBasis_rotation_smooth sym Y a A q).sub
    (contDiffAt_const.mul (ContDiffAt.sum fun μ _ => axisSquareOn_smooth Periods.plane μ Y A q))

abbrev RootRead := (Bool × Bool × Bool) × Fin 4

@[expose] noncomputable def rootBasis (sym : Finset (Bool × Bool × Bool))
    (q : RootRead → Amb n) : ℂ :=
  (((∑ g ∈ sym, inner ℝ (q (g, 1) - q (g, 0)) (q (g, 3) - q (g, 2))) / sym.card : ℝ) : ℂ)

private theorem rootBasis_smooth (sym : Finset (Bool × Bool × Bool)) (r : ℕ) :
    ContDiff ℝ r (rootBasis (n := n) sym) := by
  unfold rootBasis
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.div_const
  exact ContDiff.sum fun g _ => ((contDiff_apply ℝ _ (g, 1)).sub
    (contDiff_apply ℝ _ (g, 0))).inner ℝ
    ((contDiff_apply ℝ _ (g, 3)).sub (contDiff_apply ℝ _ (g, 2)))

@[expose] def rootRead (Y : Lattice) (f h : EdgeOf Lattice) (i : RootRead) : Lattice :=
  Y + symMap i.1 (![f.1 - Y, f.1 + unitStep f.2 - Y,
    h.1 - Y, h.1 + unitStep h.2 - Y] i.2)

private theorem rootRead_dist (Y : Lattice) (f h : EdgeOf Lattice) {D : ℕ}
    (hf : stepNorm (f.1 - Y) ≤ D ∧ stepNorm (f.1 + unitStep f.2 - Y) ≤ D)
    (hh : stepNorm (h.1 - Y) ≤ D ∧ stepNorm (h.1 + unitStep h.2 - Y) ≤ D) :
    ∀ i, Periods.plane.graphDist (rootRead Y f h i) Y ≤ D := by
  intro ⟨g,i⟩
  let d := ![f.1 - Y, f.1 + unitStep f.2 - Y,
    h.1 - Y, h.1 + unitStep h.2 - Y] i
  rw [ObsLoads.graphDist_symm]
  change Periods.plane.graphDist Y (Y + symMap g d) ≤ D
  refine (ObsLoads.graphDist_le Periods.plane (z := symMap g d) (by simp [Periods.plane])).trans ?_
  have he : stepNorm (symMap g d) = stepNorm d := by
    rw [symMap, sqMap_stepNorm, toLattice_toPlane]
  rw [he]
  fin_cases i
  · exact hf.1
  · exact hf.2
  · exact hh.1
  · exact hh.2

/-- The kinetic bilinear basis has uniform rotation jets at bounded endpoints. -/
theorem rootBasis_jet (n r : ℕ) (sym : Finset (Bool × Bool × Bool)) (u : ℝ) (hu : 0 < u)
    (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (Y : Lattice) (f h : EdgeOf Lattice)
      (E : Finset (EdgeOf Lattice)),
      (stepNorm (f.1 - Y) ≤ D ∧ stepNorm (f.1 + unitStep f.2 - Y) ≤ D) →
      (stepNorm (h.1 - Y) ≤ D ∧ stepNorm (h.1 + unitStep h.2 - Y) ≤ D) →
      Periods.plane.JetLe r u Y E
        (fun q : Config Lattice n => rootBasis sym (fun j => (q (rootRead Y f h j) : Amb n)))
        C := by
  obtain ⟨K, hK, hjet⟩ := ambient_jetLe r (rootBasis (n := n) sym) (rootBasis_smooth sym r)
  let B := u * (1 + (D : ℝ)) ^ 8
  refine ⟨(r + 1) * K * (max 1 ((r : ℝ) * B)) ^ r, by positivity, ?_⟩
  intro Y f h E hf hh
  apply hjet Periods.plane (rootRead Y f h) u B Y E (by positivity)
  dsimp [B]
  intro j
  gcongr
  exact_mod_cast rootRead_dist Y f h hf hh j

theorem rootBasis_rotation_smooth (sym : Finset (Bool × Bool × Bool))
    (Y : Lattice) (f h : EdgeOf Lattice) {m r : ℕ}
    (A : Fin m → Lattice → Skew n) (q : Config Lattice n) :
    ContDiffAt ℝ r (fun z => rootBasis sym
      (fun j => (rotateSpins A z q (rootRead Y f h j) : Amb n))) 0 :=
  ((rootBasis_smooth sym r).comp (contDiff_pi.mpr fun j =>
    (ExpCentreMean.rotatedSpin_smooth A q (rootRead Y f h j)).of_le (by simp))).contDiffAt

end SigmaModel.CountTransfer


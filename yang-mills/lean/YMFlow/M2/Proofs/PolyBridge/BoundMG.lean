module
public import YMFlow.M2.Proofs.PolyBridge.Norm
import YMFlow.Lib.LatticeSym.PC1
public import YMFlow.Lib.Poly.PC1

/-!
# x.polybridge, helper: the norm of `𝓜_Y f`

`(𝓜_Y f)_d = Sym Σ_{a} Σ_{x,y,α} Γ(x,y) f_{[x,α],a} ⊗ (∂_{y,α}Y)_{d-a}`. The radius of a product tuple is at most
`max(dist x, rad s₁) + |x-y| + spread_y(s₂)` (`spread` = the largest distance of a slot from `y`), so with
`Σ_y |Γ(x,y)| e^{r|x-y|} ≤ G` and `Σ_{s₂} e^{r spread} |∂_{y,α} Y| ≤ Yb` the norm is controlled by the bracket bound.
-/

public section

noncomputable section

open Finset

namespace YMFlow.M2.Proofs.PolyBridge

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co R : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] [CommRing R]
  [CoordAbs R] [CoordAbsLaws R] {pos : Fi ⊕ Co → Pt R} {Ys : Finset (Pt R)}

/-- The largest distance of a slot of the tuple from the slot `y`. -/
@[expose] def spread (pos : Fi ⊕ Co → Pt R) (y : Fi ⊕ Co) {n : ℕ} (s : Fin n → MSlot Fi Co N) : ℕ :=
  Finset.univ.sup fun i => pdist (pos y) (pos (s i).1)

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem rad_le_spread (y : Fi ⊕ Co) {n : ℕ} (s : Fin n → MSlot Fi Co N) :
    Lib.Poly.rad pos Ys s ≤ posDistTo Ys (pos y) + spread pos y s :=
  Lib.Poly.rad_le fun i => (Lib.LatticeSym.posDistTo_le Ys (pos y) (pos (s i).1)).trans
    (Nat.add_le_add_left (Finset.le_sup (f := fun i => pdist (pos y) (pos (s i).1)) (mem_univ i)) _)

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] [CoordAbsLaws R] in
theorem rad_split {p p' d : ℕ} (h : p + p' = d) (s : Fin d → MSlot Fi Co N) :
    Lib.Poly.rad pos Ys s = max (Lib.Poly.rad pos Ys (splitL h s)) (Lib.Poly.rad pos Ys (splitR h s)) := by
  subst h
  refine le_antisymm (Lib.Poly.rad_le fun i => ?_) (max_le (Lib.Poly.rad_le fun j => ?_) (Lib.Poly.rad_le fun j => ?_))
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (Lib.Poly.le_rad (pos := pos) (Ys := Ys) (splitL rfl s) j).trans (le_max_left _ _)
    · exact (Lib.Poly.le_rad (pos := pos) (Ys := Ys) (splitR rfl s) j).trans (le_max_right _ _)
  · exact Lib.Poly.le_rad (pos := pos) (Ys := Ys) s _
  · exact Lib.Poly.le_rad (pos := pos) (Ys := Ys) s _

omit [DecidableEq Fi] [DecidableEq Co] [CommRing R] [CoordAbs R] [CoordAbsLaws R] in
theorem sum_split {p p' d : ℕ} (h : p + p' = d) (f : (Fin p → MSlot Fi Co N) → (Fin p' → MSlot Fi Co N) → ℝ) :
    ∑ s : Fin d → MSlot Fi Co N, f (splitL h s) (splitR h s) = ∑ s₁, ∑ s₂, f s₁ s₂ := by
  subst h
  rw [← (Fin.appendEquiv p p').sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
  have hL : splitL (rfl : p + p' = p + p') ((Fin.appendEquiv p p') (s₁, s₂)) = s₁ := by
    funext i; simp [splitL]
  have hR : splitR (rfl : p + p' = p + p') ((Fin.appendEquiv p p') (s₁, s₂)) = s₂ := by
    funext i; simp [splitR]
  rw [hL, hR]

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem term_le {r : ℝ} (hr : 0 ≤ r) {p p' : ℕ} {F : MKern Fi Co N p} {G : MKern Fi Co N p'} (x y : Fi ⊕ Co)
    (s₁ : Fin p → MSlot Fi Co N) (s₂ : Fin p' → MSlot Fi Co N) :
    Real.exp (r * (max (Lib.Poly.rad pos Ys s₁) (Lib.Poly.rad pos Ys s₂) : ℕ)) * |F s₁ * G s₂| ≤
      (Real.exp (r * (pdist (pos x) (pos y) : ℕ)) *
        (Real.exp (r * (max (posDistTo Ys (pos x)) (Lib.Poly.rad pos Ys s₁) : ℕ)) * |F s₁|)) *
          (Real.exp (r * (spread pos y s₂ : ℕ)) * |G s₂|) := by
  have h1 := rad_le_spread (pos := pos) (Ys := Ys) y s₂
  have h2 := Lib.LatticeSym.posDistTo_le Ys (pos x) (pos y)
  have h3 : max (Lib.Poly.rad pos Ys s₁) (Lib.Poly.rad pos Ys s₂) ≤
      max (posDistTo Ys (pos x)) (Lib.Poly.rad pos Ys s₁) + pdist (pos x) (pos y) + spread pos y s₂ := by omega
  have h4 : Real.exp (r * (max (Lib.Poly.rad pos Ys s₁) (Lib.Poly.rad pos Ys s₂) : ℕ)) ≤
      Real.exp (r * (pdist (pos x) (pos y) : ℕ)) * Real.exp (r * (max (posDistTo Ys (pos x)) (Lib.Poly.rad pos Ys s₁) : ℕ)) *
        Real.exp (r * (spread pos y s₂ : ℕ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : ((max (Lib.Poly.rad pos Ys s₁) (Lib.Poly.rad pos Ys s₂) : ℕ) : ℝ) ≤
        (max (posDistTo Ys (pos x)) (Lib.Poly.rad pos Ys s₁) : ℕ) + (pdist (pos x) (pos y) : ℕ) + (spread pos y s₂ : ℕ) := by
      exact_mod_cast h3
    nlinarith
  rw [abs_mul]
  calc Real.exp (r * (max (Lib.Poly.rad pos Ys s₁) (Lib.Poly.rad pos Ys s₂) : ℕ)) * (|F s₁| * |G s₂|)
      ≤ (Real.exp (r * (pdist (pos x) (pos y) : ℕ)) * Real.exp (r * (max (posDistTo Ys (pos x)) (Lib.Poly.rad pos Ys s₁) : ℕ)) *
          Real.exp (r * (spread pos y s₂ : ℕ))) * (|F s₁| * |G s₂|) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

omit [DecidableEq Fi] [DecidableEq Co] in
theorem nrm_split_le {r : ℝ} (hr : 0 ≤ r) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N p)
    (G : MKern Fi Co N p') (x y : Fi ⊕ Co) :
    Lib.Poly.nrm pos Ys r 0 (fun s => F (splitL h s) * G (splitR h s)) ≤
      Real.exp (r * (pdist (pos x) (pos y) : ℕ)) * Lib.Poly.nrm pos Ys r (posDistTo Ys (pos x)) F *
                 ∑ s₂ : Fin p' → MSlot Fi Co N, Real.exp (r * (spread pos y s₂ : ℕ)) * |G s₂| := by
  unfold Lib.Poly.nrm
  simp only [Nat.zero_max]
  have e := sum_split h (fun s₁ s₂ => Real.exp (r * (max (Lib.Poly.rad pos Ys s₁) (Lib.Poly.rad pos Ys s₂) : ℕ)) * |F s₁ * G s₂|)
  have e' : ∑ s : Fin d → MSlot Fi Co N, Real.exp (r * (Lib.Poly.rad pos Ys s : ℕ)) * |F (splitL h s) * G (splitR h s)| =
      ∑ s : Fin d → MSlot Fi Co N, Real.exp (r * (max (Lib.Poly.rad pos Ys (splitL h s)) (Lib.Poly.rad pos Ys (splitR h s)) : ℕ)) *
        |F (splitL h s) * G (splitR h s)| :=
    Finset.sum_congr rfl fun s _ => by rw [← rad_split h s]
  rw [e', e]
  calc ∑ s₁, ∑ s₂, Real.exp (r * (max (Lib.Poly.rad pos Ys s₁) (Lib.Poly.rad pos Ys s₂) : ℕ)) * |F s₁ * G s₂|
      ≤ ∑ s₁, ∑ s₂, (Real.exp (r * (pdist (pos x) (pos y) : ℕ)) *
          (Real.exp (r * (max (posDistTo Ys (pos x)) (Lib.Poly.rad pos Ys s₁) : ℕ)) * |F s₁|)) *
            (Real.exp (r * (spread pos y s₂ : ℕ)) * |G s₂|) :=
        Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => term_le hr x y s₁ s₂
    _ = _ := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s₂ _ => by ring

theorem nrm_MG_term_le {r : ℝ} (hr : 0 ≤ r) (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y P : MFam Fi Co N) {G Yb : ℝ}
    (hG : ∀ x, ∑ y, |Γ x y| * Real.exp (r * (pdist (pos (Sum.inl x)) (pos (Sum.inl y)) : ℕ)) ≤ G)
    (hYb0 : 0 ≤ Yb) (hYb : ∀ y α n, ∑ s₂ : Fin n → MSlot Fi Co N,
      Real.exp (r * (spread pos (Sum.inl y) s₂ : ℕ)) * |MFam.dfine Y y α n s₂| ≤ Yb) (d : ℕ) (a : Fin (d + 1)) :
    Lib.Poly.nrm pos Ys r 0 (fun s : Fin d → MSlot Fi Co N => ∑ t : Fi × Fi × LieIdx N, Γ t.1 t.2.1 *
                 MFam.bracket Γ J P t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
          MFam.dfine Y t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)) ≤
      G * Yb * ∑ x : Fi, ∑ α : LieIdx N, Lib.Poly.nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.bracket Γ J P x α a) := by
  refine (Lib.Poly.nrm_sum_le r 0 univ _).trans ?_
  simp only [mul_assoc]
  simp only [Lib.Poly.nrm_const_mul]
  have h1 : ∀ t : Fi × Fi × LieIdx N, |Γ t.1 t.2.1| * Lib.Poly.nrm pos Ys r 0 (fun s : Fin d → MSlot Fi Co N =>
      MFam.bracket Γ J P t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
        MFam.dfine Y t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)) ≤
      |Γ t.1 t.2.1| * (Real.exp (r * (pdist (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1)) : ℕ)) *
        Lib.Poly.nrm pos Ys r (posDistTo Ys (pos (Sum.inl t.1))) (MFam.bracket Γ J P t.1 t.2.2 a) * Yb) := fun t =>
    mul_le_mul_of_nonneg_left ((nrm_split_le hr _ _ _ (Sum.inl t.1) (Sum.inl t.2.1)).trans
      (mul_le_mul_of_nonneg_left (hYb _ _ _) (mul_nonneg (Real.exp_pos _).le (Lib.Poly.nrm_nonneg _ _ _)))) (abs_nonneg _)
  refine (Finset.sum_le_sum fun t _ => h1 t).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  calc ∑ x : Fi, ∑ y : Fi, ∑ α : LieIdx N, |Γ x y| * (Real.exp (r * (pdist (pos (Sum.inl x)) (pos (Sum.inl y)) : ℕ)) *
        Lib.Poly.nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.bracket Γ J P x α a) * Yb)
      = ∑ x : Fi, ∑ α : LieIdx N, Yb * Lib.Poly.nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.bracket Γ J P x α a) *
          ∑ y : Fi, |Γ x y| * Real.exp (r * (pdist (pos (Sum.inl x)) (pos (Sum.inl y)) : ℕ)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x : Fi, ∑ α : LieIdx N, Yb * Lib.Poly.nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.bracket Γ J P x α a) * G :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun α _ =>
          mul_le_mul_of_nonneg_left (hG x) (mul_nonneg hYb0 (Lib.Poly.nrm_nonneg _ _ _))
    _ = G * Yb * ∑ x : Fi, ∑ α : LieIdx N, Lib.Poly.nrm pos Ys r (posDistTo Ys (pos (Sum.inl x))) (MFam.bracket Γ J P x α a) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ => by ring
  exact (mul_assoc _ _ _).le

theorem nrm_MG_le {r : ℝ} (hr : 0 ≤ r) (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y P : MFam Fi Co N) {C G K Yb : ℝ}
    (hC : 0 ≤ C) (hΓ : ∀ x y, |Γ x y| ≤ C) (hG0 : 0 ≤ G)
    (hG : ∀ x, ∑ y, |Γ x y| * Real.exp (r * (pdist (pos (Sum.inl x)) (pos (Sum.inl y)) : ℕ)) ≤ G) (hK1 : 1 ≤ K)
    (hK : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ a, ∑ b, |slotTheta J ϑ a b| * Real.exp (r * (pdist (pos a) (pos b) : ℕ)) ≤ K)
    (hYb0 : 0 ≤ Yb) (hYb : ∀ y α n, ∑ s₂ : Fin n → MSlot Fi Co N,
      Real.exp (r * (spread pos (Sum.inl y) s₂ : ℕ)) * |MFam.dfine Y y α n s₂| ≤ Yb)
    {D : ℕ} (hP : P.DegLE D) (d : ℕ) :
    Lib.Poly.nrm pos Ys r 0 (MFam.MG Γ J Y P d) ≤
      (d + 1) * (G * Yb * (K ^ d * (Lib.Poly.heatC C D * ((D + 1) * Lib.Poly.tot pos Ys r 0 P D)))) := by
  unfold MFam.MG
  refine (Lib.Poly.nrm_sym_le r 0 _).trans ?_
  simp only [tsum_fintype]
  refine (Lib.Poly.nrm_sum_le r 0 univ _).trans ?_
  have hB : 0 ≤ Lib.Poly.heatC C D * ((D + 1) * Lib.Poly.tot pos Ys r 0 P D) :=
    mul_nonneg (Lib.Poly.heatC_nonneg hC D) (mul_nonneg (by positivity) (Lib.Poly.tot_nonneg _ _ _ _))
  calc ∑ a : Fin (d + 1), Lib.Poly.nrm pos Ys r 0 (fun s : Fin d → MSlot Fi Co N => ∑ t : Fi × Fi × LieIdx N,
        Γ t.1 t.2.1 * MFam.bracket Γ J P t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
          MFam.dfine Y t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s))
      ≤ ∑ _a : Fin (d + 1), G * Yb * (K ^ d * (Lib.Poly.heatC C D * ((D + 1) * Lib.Poly.tot pos Ys r 0 P D))) := by
        refine Finset.sum_le_sum fun a _ => (nrm_MG_term_le hr Γ J Y P hG hYb0 hYb d a).trans ?_
        refine mul_le_mul_of_nonneg_left ((Lib.Poly.sum_nrm_bracket_le hr Γ J hC hΓ (by linarith) hK hP a).trans ?_)
          (mul_nonneg hG0 hYb0)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (Nat.lt_succ_iff.1 a.2)) hB
    _ = (d + 1) * (G * Yb * (K ^ d * (Lib.Poly.heatC C D * ((D + 1) * Lib.Poly.tot pos Ys r 0 P D)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end YMFlow.M2.Proofs.PolyBridge

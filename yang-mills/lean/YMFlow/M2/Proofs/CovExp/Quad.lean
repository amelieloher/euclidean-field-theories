module

public import YMFlow.M2.Proofs.CovExp.Wick
public import YMFlow.M2.Proofs.CovExp.Leibniz
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor26

/-!
# x.covexp, helper: the leading coefficient (e.covleading)

For `F₀ = F - F(1)`, `F₀' = F' - F'(1)` read on `Y = X ∪ X'`: the derivatives of `F₀F₀'` at the flat field
of the orders `1, 2, 3` vanish (`derivForm_mul_vanish`), and
`E[D⁴(F₀F₀')(1)[A,A,A,A]]/24 - ½E[D²F₀(1)[A,A]]·½E[D²F₀'(1)[A,A]] = quadCov` (`lead_cov`, 05:27-31).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.CovExp

variable {N : ℕ} {ε : ℝ}

/-! ## `quadCov` in the coordinates of `Y` -/

theorem sum_comm22 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (α × β))) (t := (Finset.univ : Finset (γ × δ)))
    (f := fun p q => f p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using h

/-- The sum of `tr(PSP'S)` over the coordinates, the components of `C_m` being independent. -/
theorem sum4_cv (Γ : Kern) {Y : Finset (Link ℤ)} (p p' : Link ℤ → Link ℤ → LieIdx N → LieIdx N → ℝ) :
    (sum4 fun i j k l : Idx N Y => p i.1 j.1 i.2 j.2 * cv Γ j k * p' k.1 l.1 k.2 l.2 * cv Γ l i) =
      ∑ e ∈ Y, ∑ f ∈ Y, ∑ g ∈ Y, ∑ h ∈ Y, ∑ a : LieIdx N, ∑ b : LieIdx N,
        p e f a b * Γ f g * p' g h b a * Γ h e := by
  simp only [← Finset.sum_coe_sort Y]
  unfold sum4
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Eq.trans ?_ (sum_comm22 _)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [cv, mul_ite, ite_mul]

theorem bv_restrict {X Y : Finset (Link ℤ)} (h : X ⊆ Y) (e : Link ℤ) (he : e ∈ Y) (a : LieIdx N) :
    YMFlow.Lib.Resolvent.restrictL h (bv (N := N) (Y := Y) (⟨e, he⟩, a)) =
      if hx : e ∈ X then bv (N := N) (Y := X) (⟨e, hx⟩, a) else 0 := by
  funext f
  rw [YMFlow.Lib.Resolvent.restrictL_apply]
  split_ifs with hx
  · simp only [bv, Pi.single_apply, Subtype.ext_iff]
  · have hne : (⟨f.1, h f.2⟩ : Y) ≠ ⟨e, he⟩ := fun heq => hx (by
      have := congrArg Subtype.val heq
      simp only at this
      exact this ▸ f.2)
    simp only [bv, Pi.single_apply, if_neg hne, Pi.zero_apply]

/-- The second derivative in the coordinates of `Y ⊇ X` is `quadCoeff` over `X`. -/
theorem derivX_bv {F : Field ℤ (SU N) → ℝ} {X Y : Finset (Link ℤ)} (h : X ⊆ Y)
    (hd : DependsOn F (X : Set (Link ℤ))) (hs : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (i j : Idx N Y) :
    derivX F Y 1 2 ![bv i, bv j] = quadCoeff F X i.1 j.1 i.2 j.2 := by
  obtain ⟨⟨e, he⟩, a⟩ := i
  obtain ⟨⟨f, hf⟩, b⟩ := j
  rw [YMFlow.Lib.Resolvent.derivX_restrict h hd 1 2 ((hs 1).of_le (WithTop.coe_le_coe.2 le_top))]
  have e1 : (fun l => YMFlow.Lib.Resolvent.restrictL h
      ((![bv (⟨e, he⟩, a), bv (⟨f, hf⟩, b)] : Fin 2 → Y → Lie N) l)) =
      ![if hx : e ∈ X then bv (N := N) (Y := X) (⟨e, hx⟩, a) else 0,
        if hx : f ∈ X then bv (N := N) (Y := X) (⟨f, hx⟩, b) else 0] := by
    funext l
    fin_cases l
    · exact bv_restrict h e he a
    · exact bv_restrict h f hf b
  rw [e1]
  unfold quadCoeff
  by_cases hx : e ∈ X
  · by_cases hy : f ∈ X
    · simp only [dif_pos hx, dif_pos hy]
      rfl
    · simp only [dif_pos hx, dif_neg hy]
      exact (derivX F X 1 2).map_coord_zero 1 rfl
  · simp only [dif_neg hx]
    exact (derivX F X 1 2).map_coord_zero 0 rfl

theorem quadCoeff_left {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} {e f : Link ℤ} (he : e ∉ X)
    (a b : LieIdx N) : quadCoeff F X e f a b = 0 := by
  simp only [quadCoeff, dif_neg he]

theorem quadCoeff_right {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} {e f : Link ℤ} (hf : f ∉ X)
    (a b : LieIdx N) : quadCoeff F X e f a b = 0 := by
  unfold quadCoeff
  split_ifs <;> rfl

/-- `quadCov` with the sums over a larger set of links. -/
theorem quadCov_eq (K : Construction N ε) (m : ℕ) (F F' : Field ℤ (SU N) → ℝ)
    {X X' Y : Finset (Link ℤ)} (h : X ⊆ Y) (h' : X' ⊆ Y) :
    K.quadCov m F F' X X' = 1 / 2 * ∑ e ∈ Y, ∑ f ∈ Y, ∑ g ∈ Y, ∑ k ∈ Y, ∑ a : LieIdx N, ∑ b : LieIdx N,
      quadCoeff F X e f a b * covKernel (Kseq K.params m).transInv f g *
        quadCoeff F' X' g k b a * covKernel (Kseq K.params m).transInv k e := by
  unfold Construction.quadCov
  congr 1
  rw [Finset.sum_subset h fun e _ he => by simp only [quadCoeff_left he, zero_mul, Finset.sum_const_zero]]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_subset h fun f _ hf => by simp only [quadCoeff_right hf, zero_mul, Finset.sum_const_zero]]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_subset h' fun g _ hg => by
    simp only [quadCoeff_left hg, mul_zero, zero_mul, Finset.sum_const_zero]]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_subset h' fun k _ hk => by
    simp only [quadCoeff_right hk, mul_zero, zero_mul, Finset.sum_const_zero]]

/-! ## The functions with the value `0` at the flat field -/

/-- What is used of a function of the links of `Y`: smooth, with the value and the first derivative `0`
at the flat field. -/
structure Flat (F : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) : Prop where
  dep : DependsOn F (Y : Set (Link ℤ))
  smooth : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F Y
  zero : F 1 = 0
  one : derivForm F Y 1 = 0

namespace Flat

variable {F F' : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}

theorem contDiff (h : Flat F Y) : ContDiff ℝ 4 (chart F Y 1) :=
  YMFlow.Lib.Taylor.contDiff_chart h.smooth h.dep 1

theorem chart_zero (h : Flat F Y) : chart F Y 1 0 = 0 := by
  rw [YMFlow.Lib.Graphs.chart_zero, h.zero]

theorem pd_zero (h : Flat F Y) (a : Y → Lie N) : pd a (chart F Y 1) 0 = 0 := by
  have hs : ∀ (e : Y) (Z : Lie N), fderiv ℝ (chart F Y 1) 0 (Pi.single e Z) = 0 := fun e Z => by
    have h1 := YMFlow.Lib.Taylor.derivForm_apply_mem F Y 1 (fun _ => (e : Link ℤ)) (fun _ => e.2) (fun _ => Z)
    rw [h.one] at h1
    have h2 : derivX F Y 1 1 (fun _ => Pi.single e Z) = fderiv ℝ (chart F Y 1) 0 (Pi.single e Z) :=
      iteratedFDeriv_one_apply _
    exact h2.symm.trans h1.symm
  unfold pd
  rw [← Finset.univ_sum_single a, map_sum]
  exact Finset.sum_eq_zero fun e _ => hs e _

end Flat

/-- The derivatives of `F₀F₀'` of the orders one, two and three vanish at the flat field. -/
theorem derivForm_mul_vanish {F F' : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)} (h : Flat F Y)
    (h' : Flat F' Y) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 3) : derivForm (fun U => F U * F' U) Y j = 0 := by
  have h0 := iteratedFDeriv_mul_vanish h.contDiff h'.contDiff h.chart_zero h'.chart_zero h.pd_zero
    h'.pd_zero j hj1 hj
  funext es
  by_cases hes : ∀ i, es i ∈ Y
  · ext Z
    rw [YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ hes]
    exact DFunLike.congr_fun h0 _
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ hes]
    rfl

/-- **(e.covleading)** (05:27-31). -/
theorem lead_cov {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) (m : ℕ)
    {F F' : Field ℤ (SU N) → ℝ} {X X' Y : Finset (Link ℤ)} (hX : X ⊆ Y) (hX' : X' ⊆ Y)
    (hF : Flat F Y) (hF' : Flat F' Y)
    (hd : DependsOn F (X : Set (Link ℤ))) (hs : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (hd' : DependsOn F' (X' : Set (Link ℤ))) (hs' : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F' X') :
    gaussLeading K.params m 4 (fun U => F U * F' U) Y -
        gaussLeading K.params m 2 F Y * gaussLeading K.params m 2 F' Y = K.quadCov m F F' X X' := by
  have hpsd := covMat_psd_of_km hKm m
  set P : Idx N Y → Idx N Y → ℝ := fun i j => derivX F Y 1 2 ![bv i, bv j] with hP
  set P' : Idx N Y → Idx N Y → ℝ := fun i j => derivX F' Y 1 2 ![bv i, bv j] with hP'
  set S : Idx N Y → Idx N Y → ℝ := cv (covKernel (Kseq K.params m).transInv) with hSdef
  have hsymm : ∀ i j, P' i j = P' j i := fun i j => by
    have h := YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm 2 (chart F' Y 1) 0
      (hF'.contDiff.contDiffAt.of_le (by norm_num)) (Equiv.swap 0 1) ![bv j, bv i]
    rw [show (![bv j, bv i] : Fin 2 → Y → Lie N) ∘ (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = ![bv i, bv j] from by
      funext s; fin_cases s <;> rfl] at h
    exact h
  have h4 : ∀ i j k l : Idx N Y, derivX (fun U => F U * F' U) Y 1 4 ![bv i, bv j, bv k, bv l] =
      P i j * P' k l + P k l * P' i j + P i k * P' j l + P j l * P' i k + P i l * P' j k + P j k * P' i l :=
    fun i j k l => iteratedFDeriv_four_mul hF.contDiff hF'.contDiff hF.chart_zero hF'.chart_zero
      hF.pd_zero hF'.pd_zero _ _ _ _
  rw [lead_four _ _ hpsd, lead_two _ _ hpsd, lead_two _ _ hpsd]
  simp only [h4]
  rw [wick_alg P P' S hsymm (cv_symm hKm m), quadCov_eq K m F F' hX hX', ← sum4_cv]
  have e : (sum4 fun i j k l : Idx N Y => P i j * S j k * P' k l * S l i) =
      sum4 fun i j k l : Idx N Y => quadCoeff F X i.1 j.1 i.2 j.2 * S j k *
        quadCoeff F' X' k.1 l.1 k.2 l.2 * S l i :=
    sum4_congr fun i j k l => by rw [hP, hP']; simp only [derivX_bv hX hd hs, derivX_bv hX' hd' hs']
  rw [e]
  ring

/-- `½E[D²(F₀F₀')(1)[A,A]] = 0`. -/
theorem lead_two_mul (p : BlockParams) (m : ℕ) {F F' : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (h : Flat F Y) (h' : Flat F' Y) : gaussLeading p m 2 (fun U => F U * F' U) Y = 0 := by
  unfold gaussLeading formGaussExp
  rw [derivForm_mul_vanish h h' 2 (by norm_num) (by norm_num)]
  simp [gaussTerm]

/-- Subtracting a constant does not change `quadCov`. -/
theorem quadCov_sub_const (K : Construction N ε) (m : ℕ) (F F' : Field ℤ (SU N) → ℝ) (c c' : ℝ)
    (X X' : Finset (Link ℤ)) :
    K.quadCov m (fun U => F U - c) (fun U => F' U - c') X X' = K.quadCov m F F' X X' := by
  have h : ∀ (F : Field ℤ (SU N) → ℝ) (c : ℝ) (X : Finset (Link ℤ)),
      quadCoeff (fun U => F U - c) X = quadCoeff F X := fun F c X => by
    have hD : derivX (fun U => F U - c) X 1 2 = derivX F X 1 2 :=
      congrFun (YMFlow.Lib.Taylor.iteratedFDeriv_sub_const_succ (chart F X 1) c 1) 0
    funext e f a b
    simp only [quadCoeff, hD]
  simp only [Construction.quadCov, h]

end YMFlow.M2.Proofs.CovExp

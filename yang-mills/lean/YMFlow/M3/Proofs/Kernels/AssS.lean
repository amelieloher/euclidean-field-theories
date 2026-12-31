module

public import YMFlow.M3.Proofs.Kernels.AssG

/-!
# l.kernels, helper: the symmetries of `𝒢` and `𝒮`

Magnetic translations, inversion, centraliser, the symmetries at order zero, polynomial growth; the first part of
`IsFundSol`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {S S' : Type}

lemma commute_frame {M : LieEnd N} {X : Lie N} (hM : Commute M (adMat X)) (dS : SiteData S) (dS' : SiteData S')
    {f : ℕ → S → S' → LieEnd N} (hf : ∀ n s s', Commute M (f n s s')) (n : Fin 3) (s : S) (s' : S') :
    Commute M (Lib.Resolvent.frameK X dS dS' f n s s') := by
  rw [Lib.Resolvent.frameK_apply]
  exact Commute.sum_right _ _ _ fun k _ => ((hM.pow_right k).smul_right _).mul_right (hf _ _ _)

lemma commMagnetic_frame {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} (hp : Lib.Torus.ShiftPos dS) (hp' : Lib.Torus.ShiftPos dS')
    {f : ℕ → S → S' → LieEnd N} (hc : ∀ n s s', Commute (f n s s') (adMat X))
    (hi : ∀ n u s s', f n (dS.shift u s) (dS'.shift u s') = f n s s') : (Lib.Resolvent.frameK X dS dS' f).CommMagnetic X dS dS' :=
  Lib.Torus.commMagnetic_ofFrame hp hp' (fun s s' => Lib.Resolvent.smM_frameFun f s s') (fun t s s' => Lib.Resolvent.commute_frameFun hc t s s')
    fun t u s s' => Finset.sum_congr rfl fun n _ => by rw [hi]

lemma commInv_frame (X : Lie N) {dS : SiteData S} {dS' : SiteData S'} (hp : ∀ s, dS.pos (dS.inv s) = -dS.pos s)
    (hp' : ∀ s, dS'.pos (dS'.inv s) = -dS'.pos s) {f : ℕ → S → S' → LieEnd N}
    (hi : ∀ n s s', (dS.invSign s * dS'.invSign s') • f n (dS.inv s) (dS'.inv s') = f n s s') :
    (Lib.Resolvent.frameK X dS dS' f).CommInversion dS dS' := fun n s s' => by
  rw [Lib.Resolvent.frameK_apply, Lib.Resolvent.frameK_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hp, hp', Lib.Misc.rh_neg, ← Matrix.mul_smul, hi]

lemma frameK_zero (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (f : ℕ → S → S' → LieEnd N) (s : S) (s' : S') :
    Lib.Resolvent.frameK X dS dS' f 0 s s' = f 0 s s' := by
  rw [Lib.Resolvent.frameK_apply]
  show ∑ k ∈ Finset.range (0 + 1), _ = _
  rw [zero_add, Finset.sum_range_one, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
    Matrix.one_mul]; rfl

/-- The sum of the orders has polynomial growth. -/
lemma gro_sum {g : ℕ → Us → Us → LieEnd N} (hg : Gro g) : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ u u',
    ∑ k ∈ Finset.range 3, ‖g k u u'‖ ≤ C * ((1 + ‖padS.pos u‖) * (1 + ‖padS.pos u'‖)) ^ M := by
  obtain ⟨C0, M0, hC0, h0⟩ := hg 0 (by norm_num)
  obtain ⟨C1, M1, hC1, h1⟩ := hg 1 (by norm_num)
  obtain ⟨C2, M2, hC2, h2⟩ := hg 2 (by norm_num)
  refine ⟨C0 + C1 + C2, M0 + M1 + M2, by positivity, fun u u' => ?_⟩
  have hA1 : 1 ≤ (1 + ‖padS.pos u‖) * (1 + ‖padS.pos u'‖) := one_le_mul_of_one_le_of_one_le
    (by linarith [norm_nonneg (padS.pos u)]) (by linarith [norm_nonneg (padS.pos u')])
  have hk : ∀ (C : ℝ) (m : ℕ), 0 ≤ C → m ≤ M0 + M1 + M2 → C * ((1 + ‖padS.pos u‖) * (1 + ‖padS.pos u'‖)) ^ m ≤
      C * ((1 + ‖padS.pos u‖) * (1 + ‖padS.pos u'‖)) ^ (M0 + M1 + M2) := fun C m hC hm =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 hm) hC
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, add_mul, add_mul]
  exact add_le_add (add_le_add ((h0 u u').trans (hk C0 M0 hC0 (by omega))) ((h1 u u').trans (hk C1 M1 hC1 (by omega))))
    ((h2 u u').trans (hk C2 M2 hC2 (by omega)))

/-- `(1 + ‖x‖)(1 + ‖y‖) ≤ (1 + |x| + |y|)²`. -/
lemma wt_enorm (x y : Dir → ℝ) : (1 + ‖x‖) * (1 + ‖y‖) ≤ (1 + enorm4 x + enorm4 y) ^ 2 := by
  have e1 := Lib.Poly.norm_le_enorm4 x
  have e2 := Lib.Poly.norm_le_enorm4 y
  have e3 := Lib.Misc.enorm4_nonneg x
  have e4 := Lib.Misc.enorm4_nonneg y
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)

/-- Polynomial growth of `frameK`. -/
lemma polyGrowth_frame (X : Lie N) (dS : SiteData S) (dS' : SiteData S') {j : S → Us} {j' : S' → Us}
    (hj : ∀ s, dS.pos s = padS.pos (j s)) (hj' : ∀ s, dS'.pos s = padS.pos (j' s)) {g : ℕ → Us → Us → LieEnd N}
    (hg : Gro g) : (Lib.Resolvent.frameK X dS dS' fun n s s' => g n (j s) (j' s')).PolyGrowth dS dS' := by
  obtain ⟨C, M, hC, hb⟩ := gro_sum hg
  have hD : 0 ≤ Lib.Resolvent.cA (adMat X) * C := mul_nonneg (Lib.Resolvent.cA_nonneg _) hC
  refine ⟨max (Lib.Resolvent.cA (adMat X) * C) ((2 * (4 + M) : ℕ) : ℝ), fun n s s' α β => ?_⟩
  have h1 := hb (j s) (j' s')
  rw [← hj, ← hj'] at h1
  have hB1 : 1 ≤ 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s') := by
    have := Lib.Misc.enorm4_nonneg (dS.pos s); have := Lib.Misc.enorm4_nonneg (dS'.pos s'); linarith
  have hAB := wt_enorm (dS.pos s) (dS'.pos s')
  have hA : 0 ≤ (1 + ‖dS.pos s‖) * (1 + ‖dS'.pos s'‖) := by positivity
  generalize 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s') = B at hB1 hAB ⊢
  have h2 := (Lib.Resolvent.abs_entry_le _ α β).trans (Lib.Resolvent.norm_frameK_le X dS dS' (fun n s s' => g n (j s) (j' s')) n s s')
  generalize (1 + ‖dS.pos s‖) * (1 + ‖dS'.pos s'‖) = A at h1 h2 hAB hA
  refine h2.trans ?_
  calc Lib.Resolvent.cA (adMat X) * A ^ 4 * ∑ k ∈ Finset.range 3, ‖g k (j s) (j' s')‖
      ≤ Lib.Resolvent.cA (adMat X) * A ^ 4 * (C * A ^ M) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (Lib.Resolvent.cA_nonneg _) (pow_nonneg hA 4))
    _ = Lib.Resolvent.cA (adMat X) * C * A ^ (4 + M) := by rw [pow_add]; ring
    _ ≤ Lib.Resolvent.cA (adMat X) * C * (B ^ 2) ^ (4 + M) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hAB _) hD
    _ = Lib.Resolvent.cA (adMat X) * C * B ^ ((2 * (4 + M) : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
    _ ≤ _ := mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hB1 (le_max_right _ _))
        (Real.rpow_nonneg (by linarith) _) (hD.trans (le_max_left _ _))

variable {c : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c Cj} {X : Lie N} {g : ℕ → Us → Us → LieEnd N}

lemma centr_comm {W : LocalTerms N c Cj} {X : Lie N} (hX : ‖X‖ ≤ 1) {k : SU N} (hk : adSU k X = X) :
    Commute (adSUMat k) (adMat X) :=
  (commute_of_Ex fun r => ((cmP_adSUMat W hX hk).ex r).eq.symm).symm

theorem GData.centG (H : GData W X g) (hX : ‖X‖ ≤ 1) : (GK X g).CommCentraliser X := fun k hk n s s' =>
  (commute_frame (centr_comm (W := W) hX hk) _ _ (fun n _ _ => H.cent k hk n _ _) n s s').eq

theorem GData.centS (H : GData W X g) (hX : ‖X‖ ≤ 1) : (SK X g).CommCentraliser X := fun k hk n s s' =>
  (commute_frame (centr_comm (W := W) hX hk) _ _ (fun n _ _ => H.cent k hk n _ _) n s s').eq

theorem GData.lattG (H : GData W X g) : (GK X g).LatticeSymmAtZero linkSites linkSites := by
  refine ⟨fun π s s' => ?_, fun k s s' => ?_, fun s s' => ?_⟩
  · rw [GK, frameK_zero, frameK_zero]; exact H.perm π (eL s) (eL s')
  · rw [GK, frameK_zero, frameK_zero, ← H.refl k (eL s) (eL s')]
    have e : ∀ s : Link ℤ, linkSites.reflSign k s = padS.reflSign k (eL s) := fun s => by
      show (if s.2 = k then (-1 : ℝ) else 1) = if some s.2 = some k then -1 else 1
      simp only [Option.some.injEq]
    have e' : ∀ s : Link ℤ, eL (linkSites.refl k s) = padS.refl k (eL s) := fun s => by
      show ((_ - (if s.2 = k then unit k else 0), some s.2) : Us) = (_ - (if some s.2 = some k then unit k else 0), some s.2)
      simp only [Option.some.injEq]; rfl
    rw [e, e, e', e']
  · rw [GK, frameK_zero]; exact H.col _ _

theorem GData.lattS (H : GData W X g) : (SK X g).LatticeSymmAtZero ptSites ptSites := by
  refine ⟨fun π s s' => ?_, fun k s s' => ?_, fun s s' => ?_⟩
  · rw [SK, frameK_zero, frameK_zero]; exact H.perm π (eP s) (eP s')
  · rw [SK, frameK_zero, frameK_zero, ← H.refl k (eP s) (eP s')]
    have e : ∀ s : Pt ℤ, ptSites.reflSign k s = padS.reflSign k (eP s) := fun s => by
      show (1 : ℝ) = if none = some k then -1 else 1
      rw [if_neg (by simp)]
    have e' : ∀ s : Pt ℤ, eP (ptSites.refl k s) = padS.refl k (eP s) := fun s => by
      show ((Function.update s k (-s k), none) : Us) = (Function.update s k (-s k) -
        (if none = some k then unit k else 0), none)
      rw [if_neg (by simp), sub_zero]
    rw [e, e, e', e']
  · rw [SK, frameK_zero]; exact H.col _ _

/-- **The first part of `IsFundSol`.** -/
theorem GData.part1 (H : GData W X g) (hX : ‖X‖ ≤ 1) :
    (∀ n e e', GK X g n e' e = (GK X g n e e').transpose) ∧ (∀ n x x', SK X g n x' x = (SK X g n x x').transpose) ∧
    (GK X g).CommMagnetic X linkSites linkSites ∧ (SK X g).CommMagnetic X ptSites ptSites ∧
    (GK X g).PolyGrowth linkSites linkSites ∧ (SK X g).PolyGrowth ptSites ptSites ∧
    (PK W X).MulSummable (GK X g) ∧ ((Dker0 X).adj.mul (Dker0 X)).MulSummable (SK X g) ∧
    (GK X g).MulSummable (Dker0 X) ∧ (Dker0 X).MulSummable (SK X g) ∧
    (SK X g).MulSummable (Dker0 X).adj ∧ ((SK X g).mul (Dker0 X).adj).MulSummable (Dker0 X) ∧
    (GK X g).MulSummable (Kker W X) ∧ (Dker0 X).MulSummable ((SK X g).mul (Dker0 X).adj) ∧
    (PK W X).mul (GK X g) = TKer.one ∧ ((Dker0 X).adj.mul (Dker0 X)).mul (SK X g) = TKer.one ∧
    (GK X g).mul (Dker0 X) = (Dker0 X).mul (SK X g) ∧
    ((SK X g).mul (Dker0 X).adj).mul (Dker0 X) = TKer.one ∧
    (GK X g).mul (Kker W X) + (Dker0 X).mul ((SK X g).mul (Dker0 X).adj) = TKer.one ∧
    (GK X g).CommInversion linkSites linkSites ∧ (SK X g).CommInversion ptSites ptSites ∧
    (GK X g).CommCentraliser X ∧ (SK X g).CommCentraliser X ∧
    (GK X g).LatticeSymmAtZero linkSites linkSites ∧ (SK X g).LatticeSymmAtZero ptSites ptSites := by
  refine ⟨fun n e e' => ?_, fun n x x' => ?_, ?_, ?_, ?_, ?_, (H.PG hX).1, (H.LS hX).1, Lib.Resolvent.summable_of_col (Lib.Resolvent.colFin_D X),
    Lib.Resolvent.summable_of_row (Lib.Resolvent.rowFin_D X), Lib.Resolvent.summable_of_col (Lib.Resolvent.rowFin_D X).adj, Lib.Resolvent.summable_of_col (Lib.Resolvent.colFin_D X), (H.GK_DN hX).1,
    Lib.Resolvent.summable_of_row (Lib.Resolvent.rowFin_D X), (H.PG hX).2, (H.LS hX).2, H.GD, H.SDD hX, (H.GK_DN hX).2, ?_, ?_, H.centG hX, H.centS hX,
    H.lattG, H.lattS⟩
  · exact (congrFun (congrFun (congrFun H.G_adj n) e') e).symm
  · exact (congrFun (congrFun (congrFun H.S_adj n) x') x).symm
  · exact commMagnetic_frame Lib.Torus.shiftPos_link Lib.Torus.shiftPos_link (fun n s s' => H.com n _ _) fun n u s s' => H.sh n u (eL s) (eL s')
  · exact commMagnetic_frame Lib.Torus.shiftPos_pt Lib.Torus.shiftPos_pt (fun n s s' => H.com n _ _) fun n u s s' => H.sh n u (eP s) (eP s')
  · exact polyGrowth_frame X _ _ pos_L pos_L H.gro
  · exact polyGrowth_frame X _ _ pos_P pos_P H.gro
  · refine commInv_frame X Lib.Misc.pos_inv_link Lib.Misc.pos_inv_link fun n s s' => ?_
    show ((-1 : ℝ) * -1) • _ = _
    rw [neg_one_mul, neg_neg, one_smul]; exact H.iv n (eL s) (eL s')
  · refine commInv_frame X Lib.Misc.pos_inv_pt Lib.Misc.pos_inv_pt fun n s s' => ?_
    show ((1 : ℝ) * 1) • _ = _
    rw [one_mul, one_smul]; exact H.iv n (eP s) (eP s')

end YMFlow.M3.Proofs.Kernels

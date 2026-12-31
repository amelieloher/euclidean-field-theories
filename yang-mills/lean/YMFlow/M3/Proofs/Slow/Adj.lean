module

public import YMFlow.M3.Proofs.Slow.RepM

/-!
# l.slow, helper: `b⁻²Ĩ*` reproduces the affine fields (B:467)

`Ĩ⁰` is invariant under the coarse translations (`Ξ_c` has the symmetries of a pair, x.joint (7)); a column of `Ĩ⁰` is the sum
over the `4b⁴` links of a cell of rows (`col_tsum`), so the column moments are `b³[f₂ = j]·1` and `0` (`𝔰*𝔰 = b²`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem It_trans {X : Lie N} {b : ℕ} {It : TKer N (Link ℤ) (Link ℤ)}
    (h : (XiC It).PairSymm X (jointLinkSites b) linkSites) (u : Pt ℤ) (e f : Link ℤ) :
    It 0 (e.1 + coarseZ b u, e.2) (f.1 + u, f.2) = It 0 e f :=
  commMag_zero h.1 u (Sum.inl e) f

theorem finePos_shift (b : ℕ) (u : Pt ℤ) (e : Link ℤ) (hb : (b : ℝ) ≠ 0) :
    (fineLinkSites b).pos (e.1 + coarseZ b u, e.2) = (fineLinkSites b).pos e + ptR u := by
  funext k
  simp only [fineLinkSites, midpt, ptR, coarseZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

theorem midpt_shift (u : Pt ℤ) (f : Link ℤ) : linkSites.pos (f.1 + u, f.2) = linkSites.pos f + ptR u := by
  funext k
  simp only [linkSites, midpt, ptR, Pi.add_apply, Int.cast_add]
  ring

theorem RB.smul {S S' : Type} {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : Lib.Resolvent.RB p p' F)
    (r : ℝ) : Lib.Resolvent.RB p p' (r • F) := by
  intro M
  obtain ⟨B, hB⟩ := hF M
  refine ⟨|r| * B, fun s => ?_⟩
  have e : (fun s' => ‖(r • F) s s'‖ * (1 + ‖p s - p' s'‖) ^ M) =
      fun s' => |r| * (‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M) := by
    funext s'; simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  rw [e, tsum_mul_left]
  exact ⟨(hB s).1.mul_left _, mul_le_mul_of_nonneg_left (hB s).2 (abs_nonneg _)⟩

/-- The adjoint of a translation invariant `RB` kernel from the fine to the coarse links is `RB`. -/
theorem adj_RB (K : Construction N ε) {F : Link ℤ → Link ℤ → LieEnd N}
    (hF : Lib.Resolvent.RB (fineLinkSites K.b).pos linkSites.pos F)
    (hT : ∀ u e f, F (e.1 + coarseZ K.b u, e.2) (f.1 + u, f.2) = F e f) :
    Lib.Resolvent.RB linkSites.pos (fineLinkSites K.b).pos (fun f e => (F e f).transpose) := by
  haveI : NeZero K.b := ⟨by have := K.three_le_b; omega⟩
  have hb : (K.b : ℝ) ≠ 0 := b_ne_zero K
  intro M
  obtain ⟨B, hB0, hB⟩ := hF.le M
  set G : Link ℤ → Link ℤ → ℝ := fun e f => ‖F e f‖ * (1 + ‖(fineLinkSites K.b).pos e - linkSites.pos f‖) ^ M
  have hG0 : ∀ e f, 0 ≤ G e f := fun e f => by positivity
  have hGT : ∀ u e f, G (e.1 + coarseZ K.b u, e.2) (f.1 + u, f.2) = G e f := fun u e f => by
    simp only [G, hT, finePos_shift _ _ _ hb, midpt_shift, add_sub_add_right_eq_sub]
  have hGs : ∀ e, Summable fun f => ‖G e f‖ := fun e => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hG0 e _)] using (hB e).1
  refine ⟨Fintype.card ((Dir → Fin K.b) × Dir) * B, fun f => ?_⟩
  obtain ⟨hs, ht⟩ := col_tsum K.b G hGT hGs f
  have e1 : (fun e => ‖(F e f).transpose‖ * (1 + ‖linkSites.pos f - (fineLinkSites K.b).pos e‖) ^ M) = fun e => G e f := by
    funext e; rw [Matrix.norm_transpose, norm_sub_rev]
  rw [e1]
  refine ⟨by simpa [Real.norm_eq_abs, abs_of_nonneg (hG0 _ f)] using hs, ?_⟩
  rw [ht]
  have hc : ∀ c : (Dir → Fin K.b) × Dir, ∑' z : Pt ℤ, G (cellLink c) (f.1 - z, f.2) ≤ B := fun c => by
    rw [fiber_tsum _ (hGs _)]
    refine le_trans ?_ (hB (cellLink c)).2.1
    refine (Summable.of_norm_bounded (hGs (cellLink c)) fun g => ?_).tsum_le_tsum (fun g => ?_) (hB (cellLink c)).1
    · split_ifs <;> simp
    · split_ifs
      · exact le_rfl
      · exact hG0 _ _
  calc ∑ c : (Dir → Fin K.b) × Dir, ∑' z : Pt ℤ, G (cellLink c) (f.1 - z, f.2)
      ≤ ∑ _c : (Dir → Fin K.b) × Dir, B := Finset.sum_le_sum fun c _ => hc c
    _ = _ := by simp

section Moments

variable (K : Construction N ε) {F : Link ℤ → Link ℤ → LieEnd N}
  (hF : Lib.Resolvent.RB (fineLinkSites K.b).pos linkSites.pos F)
  (hT : ∀ u e f, F (e.1 + coarseZ K.b u, e.2) (f.1 + u, f.2) = F e f)
  (hR0 : ∀ e j, ∑' f, ((1 : ℝ) * (if f.2 = j then 1 else 0)) • F e f =
    ((K.b : ℝ)⁻¹ * (if e.2 = j then 1 else 0)) • (1 : LieEnd N))
  (hR1 : ∀ e j k, ∑' f, ((1 : ℝ) * (if f.2 = j then 1 else 0) * (linkSites.pos f k - (fineLinkSites K.b).pos e k)) •
    F e f = 0)

include hF hT hR0 in
theorem col_mom0 (f : Link ℤ) (j : Dir) :
    ∑' e, ((K.b : ℝ)⁻¹ * (if e.2 = j then 1 else 0)) • ((((K.b : ℝ) ^ 2)⁻¹) • (F e f).transpose) =
      ((1 : ℝ) * (if f.2 = j then 1 else 0)) • (1 : LieEnd N) := by
  haveI : NeZero K.b := ⟨by have := K.three_le_b; omega⟩
  have hb : (K.b : ℝ) ≠ 0 := b_ne_zero K
  obtain ⟨B, -, hB⟩ := hF.le 0
  set G : Link ℤ → Link ℤ → LieEnd N := fun e f => if e.2 = j then F e f else 0
  have hGT : ∀ u e f, G (e.1 + coarseZ K.b u, e.2) (f.1 + u, f.2) = G e f := fun u e f => by simp only [G, hT]
  have hGs : ∀ e, Summable fun f => ‖G e f‖ := fun e =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun f => (show ‖G e f‖ ≤
      ‖F e f‖ * (1 + ‖(fineLinkSites K.b).pos e - linkSites.pos f‖) ^ 0 by
        simp only [G, pow_zero, mul_one]; split_ifs <;> simp)) (hB e).1
  obtain ⟨hs, ht⟩ := col_tsum K.b G hGT hGs f
  have e1 : ∀ e, ((K.b : ℝ)⁻¹ * (if e.2 = j then 1 else 0)) • ((((K.b : ℝ) ^ 2)⁻¹) • (F e f).transpose) =
      ((K.b : ℝ)⁻¹ * ((K.b : ℝ) ^ 2)⁻¹) • (G e f).transpose := fun e => by
    simp only [G]; split_ifs <;> simp [smul_smul]
  simp only [e1]
  have hsT : Summable fun e => (G e f).transpose :=
    Summable.of_norm (by simpa only [Matrix.norm_transpose] using hs)
  rw [hsT.tsum_const_smul, ← Matrix.transpose_tsum]
  erw [ht]
  have hc : ∀ c : (Dir → Fin K.b) × Dir, ∑' z : Pt ℤ, G (cellLink c) (f.1 - z, f.2) =
      if c.2 = j then ((K.b : ℝ)⁻¹ * (if c.2 = f.2 then 1 else 0)) • (1 : LieEnd N) else 0 := fun c => by
    by_cases h : c.2 = j
    · have e : (fun z : Pt ℤ => G (cellLink c) (f.1 - z, f.2)) = fun z => F (cellLink c) (f.1 - z, f.2) :=
        funext fun z => if_pos h
      have hFs : Summable fun g => ‖F (cellLink c) g‖ := by simpa using (hB (cellLink c)).1
      rw [e, if_pos h]
      refine (fiber_tsum (F (cellLink c)) hFs f.1 f.2).trans (Eq.trans ?_ (hR0 (cellLink c) f.2))
      exact tsum_congr fun g => by split_ifs <;> simp
    · have e : (fun z : Pt ℤ => G (cellLink c) (f.1 - z, f.2)) = fun _ => 0 := funext fun z => if_neg h
      rw [e, if_neg h, tsum_zero]
  have hsum : ∑ c : (Dir → Fin K.b) × Dir, (if c.2 = j then ((K.b : ℝ)⁻¹ * (if c.2 = f.2 then 1 else 0)) •
      (1 : LieEnd N) else 0) = (((K.b : ℝ) ^ 4) * ((K.b : ℝ)⁻¹ * (if f.2 = j then 1 else 0))) • (1 : LieEnd N) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_smul]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      nsmul_eq_mul, eq_comm (a := j)]
    push_cast; ring
  erw [Finset.sum_congr rfl fun c _ => hc c]
  rw [hsum, Matrix.transpose_smul, Matrix.transpose_one, smul_smul]
  congr 1
  split_ifs <;> field_simp

theorem norm_coord_smul_le (x : Dir → ℝ) (k : Dir) (A : LieEnd N) : ‖x k • A‖ ≤ ‖A‖ * (1 + ‖x‖) ^ 1 := by
  rw [norm_smul, pow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x k).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)

include hF hT hR1 in
theorem col_mom1 (f : Link ℤ) (j k : Dir) :
    ∑' e, ((K.b : ℝ)⁻¹ * (if e.2 = j then 1 else 0) * ((fineLinkSites K.b).pos e k - linkSites.pos f k)) •
      ((((K.b : ℝ) ^ 2)⁻¹) • (F e f).transpose) = 0 := by
  haveI : NeZero K.b := ⟨by have := K.three_le_b; omega⟩
  have hb : (K.b : ℝ) ≠ 0 := b_ne_zero K
  obtain ⟨B, -, hB⟩ := hF.le 1
  set H : Link ℤ → Link ℤ → LieEnd N := fun e f => ((fineLinkSites K.b).pos e k - linkSites.pos f k) • F e f
  have hHs : ∀ e, Summable fun f => ‖H e f‖ := fun e =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun f => norm_coord_smul_le ((fineLinkSites K.b).pos e - linkSites.pos f) k (F e f)) (hB e).1
  set G : Link ℤ → Link ℤ → LieEnd N := fun e f => if e.2 = j then H e f else 0
  have hGT : ∀ u e f, G (e.1 + coarseZ K.b u, e.2) (f.1 + u, f.2) = G e f := fun u e f => by
    simp only [G, H, hT, finePos_shift _ _ _ hb, midpt_shift, Pi.add_apply, add_sub_add_right_eq_sub]
  have hGs : ∀ e, Summable fun f => ‖G e f‖ := fun e =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun f => (show ‖G e f‖ ≤ ‖H e f‖ by
        simp only [G]; split_ifs <;> simp)) (hHs e)
  obtain ⟨hs, ht⟩ := col_tsum K.b G hGT hGs f
  have e1 : ∀ e, ((K.b : ℝ)⁻¹ * (if e.2 = j then 1 else 0) * ((fineLinkSites K.b).pos e k - linkSites.pos f k)) •
      ((((K.b : ℝ) ^ 2)⁻¹) • (F e f).transpose) = ((K.b : ℝ)⁻¹ * ((K.b : ℝ) ^ 2)⁻¹) • (G e f).transpose := fun e => by
    simp only [G, H]
    split_ifs
    · rw [Matrix.transpose_smul, smul_smul, smul_smul]; congr 1; ring
    · simp
  simp only [e1]
  have hsT : Summable fun e => (G e f).transpose :=
    Summable.of_norm (by simpa only [Matrix.norm_transpose] using hs)
  rw [hsT.tsum_const_smul, ← Matrix.transpose_tsum]
  erw [ht]
  have hc : ∀ c : (Dir → Fin K.b) × Dir, ∑' z : Pt ℤ, G (cellLink c) (f.1 - z, f.2) = 0 := fun c => by
    by_cases h : c.2 = j
    · have e : (fun z : Pt ℤ => G (cellLink c) (f.1 - z, f.2)) = fun z => H (cellLink c) (f.1 - z, f.2) :=
        funext fun z => if_pos h
      rw [e]
      refine (fiber_tsum (H (cellLink c)) (hHs _) f.1 f.2).trans ?_
      have e2 : (fun g : Link ℤ => if g.2 = f.2 then H (cellLink c) g else 0) = fun g =>
          -(((1 : ℝ) * (if g.2 = f.2 then 1 else 0) * (linkSites.pos g k - (fineLinkSites K.b).pos (cellLink c) k)) •
            F (cellLink c) g) := funext fun g => by
        simp only [H]; split_ifs
        · rw [← neg_smul]; congr 1; ring
        · simp
      rw [e2, tsum_neg]; erw [hR1]; rw [neg_zero]
    · have e : (fun z : Pt ℤ => G (cellLink c) (f.1 - z, f.2)) = fun _ => 0 := funext fun z => if_neg h
      rw [e, tsum_zero]
  erw [Finset.sum_congr rfl fun c _ => hc c]
  simp

include hF hT hR0 hR1 in
/-- **Clause (9) of l.slow** in terms of the moments of the rows. -/
theorem adj_rep (c : Dir → Lie N) (d : Dir → Dir → Lie N) :
    Lib.Resolvent.app (fun f e => (((K.b : ℝ) ^ 2)⁻¹) • (F e f).transpose)
        (affineField (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd c d) =
      affineField linkSites.pos (fun _ => 1) Prod.snd c d := by
  exact rep_of_moments (F := fun f e => (((K.b : ℝ) ^ 2)⁻¹) • (F e f).transpose)
    ((RB.smul (adj_RB K hF hT)) (((K.b : ℝ) ^ 2)⁻¹)) 1 (K.b : ℝ)⁻¹ Prod.snd Prod.snd
    (fun f j => col_mom0 K hF hT hR0 f j) (fun f j k => col_mom1 K hF hT hR1 f j k) c d

end Moments

end YMFlow.M3.Proofs.Slow

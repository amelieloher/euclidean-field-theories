module

public import YMFlow.M3.Proofs.Kernels.Cont

/-!
# l.kernels, helper: the asymptotics of `ĝ`

`(2π)⁻⁴ext(ĝ_n) = LG_n + F + h` on the cosets, `LG_n` the singular part of the kernel of the continuum, `F` in the class
`S^{2n-4,1}` at infinity, `h` a polynomial (with `h(0) = 0` for `n = 2`).
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {N : ℕ} {χ : ℝ → ℝ}

/-- `log|d|²`. -/
def lgC (d : Dir → ℝ) : ℂ := (Real.log (esq d) : ℂ)

/-! ## The explicit symbols -/

lemma isPoly_esqC : IsPoly esqC := by
  have h : IsPoly fun d : Dir → ℝ => ∑ i, (d i : ℂ) * (d i : ℂ) := isPoly_sum _ fun i _ => (isPoly_coord i).mul (isPoly_coord i)
  have e : esqC = fun d : Dir → ℝ => ∑ i, (d i : ℂ) * (d i : ℂ) := by
    funext d; unfold esqC esq; push_cast; simp only [pow_two]
  rw [e]; exact h

lemma isCl_coordC (b : Dir) : IsCl 1 0 fun d : Dir → ℝ => (d b : ℂ) := (isCl_coord b).clm ofRealCLM

lemma asyP_rad1 (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) (L : Set (Dir → ℝ)) :
    AsyP χ L (-4) (fun k => chC χ k * rad 1 k) fun d => (4 * Real.pi ^ 2 : ℝ) * rad 1 d :=
  AsyP.of_eqP (ext_rad1 hχ L) ((isCl_H1 hE hχ).congr fun d _ => by simp [rad])

/-- The constant of `H2`. -/
def kH2 (χ : ℝ → ℝ) : ℂ := ((Real.pi ^ 2 * (1 + Real.log 4 - cEin)) : ℝ) + cH2 χ

/-- `H2 + π² log|d|² - const`. -/
def rH2 (χ : ℝ → ℝ) (d : Dir → ℝ) : ℂ := H2 χ d + (Real.pi ^ 2 : ℝ) * lgC d - kH2 χ

lemma isCl_rH2 (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) : IsCl (-2) 1 (rH2 χ) :=
  (isCl_H2 hE hχ).congr fun d _ => by simp [rH2, lgC, kH2]

lemma symBd_rad2 (hχ : IsCutoff χ) : SymBd (-4) fun k => chC χ k * rad 2 k :=
  IsSy.symBd ((isSy_chC_mul hχ (isSy_rad 2)).cast (by push_cast; norm_num))

lemma asyP_rad2 (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) (L : Set (Dir → ℝ)) :
    AsyP χ L (-2) (fun k => chC χ k * rad 2 k) fun d => -((Real.pi ^ 2 : ℝ) * lgC d) := by
  have h1 : EqP L (ext χ 3 fun k => chC χ k * rad 2 k) (H2 χ) :=
    (eqP_ext_mono hχ (symBd_rad2 hχ) (n := 3) (n' := 1) (by norm_num) (by norm_num)).trans (ext_rad2 hχ L)
  have h2 : EqP L (H2 χ) fun d => H2 χ d - kH2 χ := EqP.of_poly (by
    simpa using isPoly_const (kH2 χ))
  refine AsyP.of_eqP (h1.trans h2) ((isCl_rH2 hE hχ).congr fun d _ => ?_)
  unfold rH2; ring

/-- The symbol `χ̃∂_b²|k|^{-4}`. -/
def sB (χ : ℝ → ℝ) (b : Dir) (k : Dir → ℝ) : ℂ := chC χ k * (-4 * rad 3 k + 24 * ((k b : ℂ) * (k b : ℂ) * rad 4 k))

lemma isSy_coordC (b : Dir) : IsSy 1 fun k : Dir → ℝ => (k b : ℂ) :=
  isSy_clm (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) b))

lemma symBd_sB (hχ : IsCutoff χ) (b : Dir) : SymBd (-6) (sB χ b) := by
  have a1 := ((isSy_const (-4 : ℂ)).mul (isSy_rad 3)).cast (b := -6) (by norm_num)
  have a2 := ((isSy_const (24 : ℂ)).mul (((isSy_coordC b).mul (isSy_coordC b)).mul (isSy_rad 4))).cast (b := -6)
    (by norm_num)
  exact IsSy.symBd ((isSy_chC_mul hχ (a1.add a2)).cast (by push_cast; norm_num))

lemma asyP_sB (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) (b : Dir) (L : Set (Dir → ℝ)) :
    AsyP χ L 0 (sB χ b) fun d => (Real.pi ^ 2 : ℝ) * ((d b : ℂ) * d b * lgC d) := by
  obtain ⟨F, hF, h1⟩ := ext_pd2 hχ b
  have h1' : EqP L (ext χ 3 (sB χ b)) fun d => -((d b : ℂ) * ((d b : ℂ) * H2 χ d)) + F d :=
    (EqP.of_eq fun d _ => ext_congr χ 3 (fun k hk => by
      show chC χ k * _ = chC χ k * _
      exact congrArg _ (pd2_rad2 b hk).symm) d).trans (h1.mono (subset_univ L))
  have h2 : EqP L (fun d => -((d b : ℂ) * ((d b : ℂ) * H2 χ d)) + F d)
      fun d => -((d b : ℂ) * ((d b : ℂ) * (H2 χ d - kH2 χ))) + F d := EqP.of_poly (by
    have := (((isPoly_coord b).mul (isPoly_coord b)).const_mul (kH2 χ)).neg
    convert this using 2
    ring)
  refine AsyP.of_eqP (h1'.trans h2) ?_
  have h3 : IsCl 0 1 fun d => (d b : ℂ) * d b * rH2 χ d :=
    (((isCl_coordC b).mul (isCl_coordC b)).mul (isCl_rH2 hE hχ)).mono (by norm_num) (by norm_num)
  refine ((hF 0).mono le_rfl (Nat.zero_le 1)).sub h3 |>.congr fun d _ => ?_
  unfold rH2; ring

lemma asyP_rad3 (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) (L : Set (Dir → ℝ)) :
    AsyP χ L 0 (fun k => chC χ k * rad 3 k) fun d => (Real.pi ^ 2 / 8 : ℝ) * (esqC d * lgC d) := by
  have h := (AsyP.sum hχ Finset.univ (fun b _ => symBd_sB hχ b) (by norm_num)
    fun b _ => asyP_sB hE hχ b L).const_mul (1 / 8)
  refine h.congr (fun k hk => ?_) fun d => ?_
  · have e := rad_succ_mul 3 hk
    have e2 : esqC k = ∑ b, (k b : ℂ) * k b := by unfold esqC esq; push_cast; simp only [pow_two]
    rw [e2] at e
    simp only [sB, Fin.sum_univ_four] at e ⊢
    linear_combination 3 * chC χ k * e
  · have e2 : esqC d = ∑ b, (d b : ℂ) * d b := by unfold esqC esq; push_cast; simp only [pow_two]
    rw [e2]
    simp only [Fin.sum_univ_four]
    push_cast
    ring

lemma asyP_qf (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) (L : Set (Dir → ℝ)) :
    AsyP χ L 0 (fun k => chC χ k * (qfC k * rad 4 k)) fun d => (Real.pi ^ 2 / 24 : ℝ) * (qfC d * lgC d) := by
  have hb := symBd_sB hχ
  have ha := asyP_sB hE hχ (L := L)
  have hc : ∀ b, SymBd (-6) fun k => -1 * sB χ b k := fun b => (hb b).const_mul (-1)
  have h01 := (ha 0).add hχ (hb 0) (hb 1) (by norm_num) (by norm_num) (ha 1)
  have h23 := ((ha 2).const_mul (-1)).add hχ (hc 2) (hc 3) (by norm_num) (by norm_num) ((ha 3).const_mul (-1))
  have h := (h01.add hχ ((hb 0).add (hb 1)) ((hc 2).add (hc 3)) (by norm_num) (by norm_num) h23).const_mul (1 / 24)
  have e2 : ∀ d : Dir → ℝ, esqC d = ∑ b, (d b : ℂ) * d b := fun d => by
    unfold esqC esq; push_cast; simp only [pow_two]
  refine h.congr (fun k _ => ?_) fun d => ?_
  · simp only [sB, qfC, e2, Fin.sum_univ_four]; ring
  · simp only [qfC, e2, Fin.sum_univ_four]; push_cast; ring

/-! ## The singular parts -/

/-- The singular part of `(2π)⁻⁴ext(ĝ_n)`. -/
def LG (X : Lie N) (n : ℕ) (p p' : Ui N) (d : Dir → ℝ) : ℂ :=
  match n with
  | 0 => ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * rad 1 d * (1 : Matrix (Ui N) (Ui N) ℂ) p p'
  | 1 => ((1 / (16 * Real.pi ^ 2) : ℝ) : ℂ) * lgC d * BU X p p'
  | 2 => ((1 / (128 * Real.pi ^ 2) : ℝ) : ℂ) * (esqC d * lgC d) * (BU X * BU X) p p' -
      ((1 / (384 * Real.pi ^ 2) : ℝ) : ℂ) * (qfC d * lgC d) * (AmU X * AmU X) p p'
  | _ => 0

lemma cpi_pi (c : ℝ) : cpi * ((c * Real.pi ^ 2 : ℝ) : ℂ) = ((c / (16 * Real.pi ^ 2) : ℝ) : ℂ) := by
  unfold cpi
  rw [← ofReal_inv, ← ofReal_mul]
  congr 1
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- The explicit part. -/
lemma asyP_gc (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) (X : Lie N) {n : ℕ} (hn : n ≤ 2) (p p' : Ui N)
    (L : Set (Dir → ℝ)) :
    AsyP χ L (2 * n - 4) (fun k => cpi * (chC χ k * gc X n k p p')) (LG X n p p') := by
  interval_cases n
  · refine (((asyP_rad1 hE hχ L).const_mul (cpi * (1 : Matrix (Ui N) (Ui N) ℂ) p p')).mono (by norm_num)
      subset_rfl).congr (fun k _ => ?_) fun d => ?_
    · show _ = cpi * (chC χ k * (rad 1 k * (1 : Matrix (Ui N) (Ui N) ℂ) p p'))
      ring
    · have := cpi_pi 4
      rw [show (4 / (16 * Real.pi ^ 2) : ℝ) = 1 / (4 * Real.pi ^ 2) by ring] at this
      show _ = ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * rad 1 d * (1 : Matrix (Ui N) (Ui N) ℂ) p p'
      rw [← this]; ring
  · refine (((asyP_rad2 hE hχ L).const_mul (-(cpi * BU X p p'))).mono (by norm_num) subset_rfl).congr
      (fun k _ => ?_) fun d => ?_
    · show _ = cpi * (chC χ k * (rad 2 k * -(BU X p p')))
      ring
    · have := cpi_pi 1
      rw [one_mul] at this
      show _ = ((1 / (16 * Real.pi ^ 2) : ℝ) : ℂ) * lgC d * BU X p p'
      rw [← this]; ring
  · have s3 : SymBd (-6) fun k => cpi * (BU X * BU X) p p' * (chC χ k * rad 3 k) :=
      (IsSy.symBd ((isSy_chC_mul hχ (isSy_rad 3)).cast (by push_cast; norm_num))).const_mul _
    have hq : IsSy 2 qfC := by
      have a := ((isSy_const (2 : ℂ)).mul ((isSy_coordC 0).mul (isSy_coordC 0))).cast (b := 2) (by norm_num)
      have b := ((isSy_const (2 : ℂ)).mul ((isSy_coordC 1).mul (isSy_coordC 1))).cast (b := 2) (by norm_num)
      exact (a.add b).sub isSy_esqC
    have s4 : SymBd (-6) fun k => -(cpi * (AmU X * AmU X) p p') * (chC χ k * (qfC k * rad 4 k)) :=
      (IsSy.symBd ((isSy_chC_mul hχ (hq.mul (isSy_rad 4))).cast (by push_cast; norm_num))).const_mul _
    have h := ((asyP_rad3 hE hχ L).const_mul (cpi * (BU X * BU X) p p')).add hχ s3 s4 (by norm_num) (by norm_num)
      ((asyP_qf hE hχ L).const_mul (-(cpi * (AmU X * AmU X) p p')))
    refine (h.mono (by norm_num) subset_rfl).congr (fun k _ => ?_) fun d => ?_
    · show _ = cpi * (chC χ k * (rad 3 k * (BU X * BU X) p p' + (qfC k * rad 4 k) * -((AmU X * AmU X) p p')))
      ring
    · have h1 := cpi_pi (1 / 8)
      have h2 := cpi_pi (1 / 24)
      rw [show (1 / 8 / (16 * Real.pi ^ 2) : ℝ) = 1 / (128 * Real.pi ^ 2) by ring,
        show (1 / 8 * Real.pi ^ 2 : ℝ) = Real.pi ^ 2 / 8 by ring] at h1
      rw [show (1 / 24 / (16 * Real.pi ^ 2) : ℝ) = 1 / (384 * Real.pi ^ 2) by ring,
        show (1 / 24 * Real.pi ^ 2 : ℝ) = Real.pi ^ 2 / 24 by ring] at h2
      show _ = ((1 / (128 * Real.pi ^ 2) : ℝ) : ℂ) * (esqC d * lgC d) * (BU X * BU X) p p' -
        ((1 / (384 * Real.pi ^ 2) : ℝ) : ℂ) * (qfC d * lgC d) * (AmU X * AmU X) p p'
      rw [← h1, ← h2]; ring

/-! ## The asymptotics -/

/-- The hypotheses on the symbols of `p` near `0`. -/
structure NearP (X : Lie N) (p : ℕ → Us → Us → LieEnd N) : Prop where
  sd : SD p
  d0 : IsSy 4 fun k => symF p 0 k - rc X 0 k
  d1 : IsSy 2 fun k => symF p 1 k - rc X 1 k

lemma entF_shift (X : Lie N) (p : ℕ → Us → Us → LieEnd N) (n : ℕ) (o o' : Option Dir) (δ β : LieIdx N) (b : Dir)
    (k : Dir → ℝ) : entF (ghat X p) n o o' δ β (k + Pi.single b (2 * Real.pi)) =
      sgO b o * sgO b o' * entF (ghat X p) n o o' δ β k :=
  (qper_gF X p b n).entry k (o, δ) (o', β)

/-- **The asymptotics of `(2π)⁻⁴ext(ĝ_n)`.** -/
theorem asym (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) {X : Lie N} {p : ℕ → Us → Us → LieEnd N} (hp : NearP X p)
    {n : ℕ} (hn : n ≤ 2) (o o' : Option Dir) (δ β : LieIdx N) : ∃ F h, IsCl (2 * n - 4) 1 F ∧ Adm n h ∧
      ∀ d ∈ cosU o o', cpi * ext χ 3 (entF (ghat X p) n o o' δ β) d = LG X n (o, δ) (o', β) d + F d + h d := by
  set σ := entF (ghat X p) n o o' δ β
  set c : (Dir → ℝ) → ℂ := fun k => gc X n k (o, δ) (o', β)
  have hσ : IsSy (-2 - 2 * n) σ := (isSy_gF hp.sd hn).entry (o, δ) (o', β)
  have hdiff : IsSy (-(2 * n : ℝ)) fun k => σ k - c k := (ghat_sub_gc X hp.sd hp.d0 hp.d1 hn).entry (o, δ) (o', β)
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have h1 : AsyP χ (cosU o o') (2 * n - 4) (fun k => cpi * (chC χ k * (σ k - c k))) fun _ => 0 := by
    obtain ⟨F, _, hF, e⟩ := near_ext hE hχ hn hdiff
    have := (AsyP.of_eqP (Φ := fun _ => 0) (e.mono (subset_univ (cosU o o'))) (hF.congr fun d _ => by simp)).const_mul cpi
    exact this.congr (fun _ _ => rfl) fun _ => mul_zero _
  have h2 : AsyP χ (cosU o o') (2 * n - 4) (fun k => cpi * ((1 - chC χ k) * σ k)) fun _ => 0 := by
    obtain ⟨F, _, hF, e⟩ := far_ext hχ hσ.1 o o' (fun b k => entF_shift X p n o o' δ β b k) 3
    have := (AsyP.of_eqP (Φ := fun _ => 0) e (((hF (2 * n - 4)).mono le_rfl (Nat.zero_le 1)).congr
      fun d _ => by simp)).const_mul cpi
    exact this.congr (fun _ _ => rfl) fun _ => mul_zero _
  have h3 := asyP_gc hE hχ X hn (o, δ) (o', β) (cosU o o')
  have bσ : IsSy ((-6 : ℤ) : ℝ) σ := hσ.mono (by push_cast; linarith)
  have bd : IsSy ((-6 : ℤ) : ℝ) fun k => σ k - c k := hdiff.mono (by push_cast; linarith)
  have bc : IsSy ((-6 : ℤ) : ℝ) c := (bσ.sub bd).congr fun k _ => by ring
  have b1 : SymBd (-6) fun k => cpi * (chC χ k * (σ k - c k)) := (isSy_chC_mul hχ bd).symBd.const_mul _
  have b2 : SymBd (-6) fun k => cpi * ((1 - chC χ k) * σ k) := by
    refine SymBd.const_mul ?_ cpi
    exact ((((isSy_const (1 : ℂ)).sub (isSy_chC hχ)).mul bσ).cast (zero_add _)).symBd
  have b3 : SymBd (-6) fun k => cpi * (chC χ k * c k) := (isSy_chC_mul hχ bc).symBd.const_mul _
  have h := (h1.add hχ b1 b2 (by norm_num) (by norm_num) h2).add hχ (b1.add b2) b3 (by norm_num) (by norm_num) h3
  obtain ⟨F, h, hF, hh, e⟩ := h.congr (τ := fun k => cpi * σ k) (Ψ := LG X n (o, δ) (o', β)) (fun k _ => by ring)
    (fun d => by ring)
  rcases eq_or_ne n 2 with h2 | h2
  · refine ⟨fun d => F d + h 0, fun d => h d - h 0, hF.add ((isCl_const (h 0)).mono ?_ (Nat.zero_le 1)),
      ⟨hh.sub (isPoly_const _), fun _ => by simp⟩, fun d hd => ?_⟩
    · rw [h2]; norm_num
    · rw [← ext_const_mul, e d hd]; ring
  · exact ⟨F, h, hF, ⟨hh, fun h => absurd h h2⟩, fun d hd => by rw [← ext_const_mul, e d hd]⟩

end YMFlow.M3.Proofs.Kernels

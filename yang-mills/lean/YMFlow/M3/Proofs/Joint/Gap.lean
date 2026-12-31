module

public import YMFlow.M3.Proofs.Joint.GapG
public import YMFlow.M3.Statements.Frames

/-!
# x.joint, helper: clause (6), the gap

For `A` of finite support, `P = ΠA = A - ∇φ` (`PiCirc_apply`). With the axial gauge `ψ = ψ_A`, `A' = A - ∇ψ` has
finite support and vanishes on `𝒯`, and `P = A' + ∇χ` with `χ = ψ - φ` bounded and internal. Then
`(𝒦_f + Q'*Q')P = (𝒦_f + Q'*Q')A'` (`KfQ0_grad`), `⟨P,(𝒦_f + Q'*Q')P⟩ = ⟨A',(𝒦_f + Q'*Q')A'⟩` (symmetry and
`KfQ0_grad`), `‖P‖² ≤ ‖A'‖²` (`⟨P,∇χ⟩ = 0`, `PiA_orth`) and `c‖A'‖² ≤ ⟨A',(𝒦_f + Q'*Q')A'⟩` (`hessGe_lie`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (KfQ0_eq_hess KfQ0_grad KfQ0_row KfQ0_symm PiA_summable PiCirc_apply hessGe_lie norm_fineX_le norm_matAct_le phiA_coarse phiA_summable)

variable {N : ℕ} {ε : ℝ}

theorem mx_KfQ0_symm {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (e e' : Link ℤ) : mx (KfQ K W0 X 0 e' e) = mx (KfQ K W0 X 0 e e') := by
  rw [KfQ0_symm K W0 X hX e e', YMFlow.Lib.Critical.mx_transpose]

/-- **Clause (6)** for one gapped `S∘` and one `A` of finite support. -/
theorem gap {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (hKD : (KfQ K W0 X).mul (fineD K.b X) = 0) (cg : ℝ) (hcg0 : 0 < cg)
    (hcg : M2.HessGe (hessExpZ K W0 1 0) cg) (So : TKer N (Pt ℤ) (Pt ℤ)) (hS : IsGappedLapInv K X So)
    (A : Link ℤ → Lie N) (s : Finset (Link ℤ)) (hA : ∀ e ∉ s, A e = 0) :
    let PA := (PiCirc K X So).apply 0 A
    let KA := (KfQ K W0 X).apply 0 PA
    (∀ e, Summable fun e' => ‖matAct (KfQ K W0 X 0 e e') (PA e')‖) ∧
      Summable (fun e => ‖PA e‖ ^ 2) ∧ Summable (fun e => inner ℝ (PA e) (KA e)) ∧
      cg * ∑' e, ‖PA e‖ ^ 2 ≤ ∑' e, inner ℝ (PA e) (KA e) := by
  intro PA KA
  have hb : 1 ≤ K.b := K.b_pos
  set Kf := KfQ K W0 X 0
  set φ := YMFlow.Lib.Ward.phiA K.b X So A
  set ψ := psiA K.b A
  set A' : Link ℤ → Lie N := fun e => A e - (ψ e.tgt - ψ e.1)
  set χ : Pt ℤ → Lie N := fun x => ψ x - φ x
  have hP : ∀ e, PA e = A e - (φ e.tgt - φ e.1) := PiCirc_apply K X So hS A s hA
  have hPA : ∀ e, PA e = A' e + (χ e.tgt - χ e.1) := fun e => by
    rw [hP]
    simp only [A', χ]
    abel
  obtain ⟨s', hs'⟩ := gauge_support hb A s hA
  have hA'T : ∀ e, inTree K.b e → A' e = 0 := fun e he => by
    simp only [A']
    rw [grad_psiA_tree hb A e he, sub_self]
  -- bounds
  have hφs := phiA_summable K X So hS A s hA
  obtain ⟨Z, hZ⟩ := psiA_support hb A s hA
  obtain ⟨Mχ, hχM⟩ : ∃ M : ℝ, ∀ x, ‖χ x‖ ≤ M := ⟨∑ z ∈ Z, ‖ψ z‖ + ∑' x, ‖φ x‖, fun x =>
    (norm_sub_le _ _).trans (add_le_add (bdd_of_support ψ Z hZ x) (le_tsum_of_summable hφs (fun _ => norm_nonneg _) x))⟩
  have hχ0 : ∀ x, InCoarseZ K.b x → χ x = 0 := fun x hx => by
    simp only [χ, ψ, φ]
    rw [psiA_coarse _ _ _ hx, phiA_coarse K X So hS A x hx, sub_zero]
  have hMχ0 : 0 ≤ Mχ := (norm_nonneg _).trans (hχM 0)
  have hgχ : ∀ e : Link ℤ, ‖χ e.tgt - χ e.1‖ ≤ 2 * Mχ := fun e => (norm_sub_le _ _).trans (by linarith [hχM e.tgt, hχM e.1])
  have hPs : Summable fun e => ‖PA e‖ := by
    have := PiA_summable K X So hS A s hA
    exact this.congr fun e => by rw [hP]
  obtain ⟨BP, hPB, hBP0⟩ : ∃ BP : ℝ, (∀ e, ‖PA e‖ ≤ BP) ∧ 0 ≤ BP :=
    ⟨_, le_tsum_of_summable hPs fun _ => norm_nonneg _, tsum_nonneg fun _ => norm_nonneg _⟩
  have hrow := KfQ0_row K W0 X hX
  have hcol : ∀ e', Summable fun e => mx (Kf e e') := fun e' =>
    (hrow e').congr fun e => mx_KfQ0_symm K W0 X hX e e'
  -- (i)
  have h1 : ∀ e, Summable fun e' => ‖matAct (Kf e e') (PA e')‖ := fun e =>
    ((hrow e).mul_right BP).of_nonneg_of_le (fun _ => norm_nonneg _) fun e' =>
      (norm_matAct_le _ _).trans (mul_le_mul_of_nonneg_left (hPB e') (mx_nonneg _))
  -- (ii)
  have h2 : Summable fun e => ‖PA e‖ ^ 2 :=
    (hPs.mul_left BP).of_nonneg_of_le (fun _ => sq_nonneg _) fun e => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hPB e) (norm_nonneg _)
  -- `KA = K A'`
  let KA' : Link ℤ → Lie N := fun e => ∑ e' ∈ s', matAct (Kf e e') (A' e')
  have hKA : ∀ e, KA e = KA' e := fun e => by
    have hs1 : Summable fun e' => matAct (Kf e e') (A' e') :=
      summable_of_ne_finset_zero (s := s') fun e' he' => by
        rw [show A' e' = 0 from hs' e' he', YMFlow.Lib.Misc.matAct_zero]
    have hs2 : Summable fun e' => matAct (Kf e e') (χ e'.tgt - χ e'.1) :=
      Summable.of_norm (((hrow e).mul_right (2 * Mχ)).of_nonneg_of_le (fun _ => norm_nonneg _) fun e' =>
        (norm_matAct_le _ _).trans (mul_le_mul_of_nonneg_left (hgχ e') (mx_nonneg _)))
    show ∑' e', matAct (Kf e e') (PA e') = _
    simp only [hPA, Lib.SUChart.matAct_add]
    rw [hs1.tsum_add hs2, KfQ0_grad K W0 X hX hKD e χ hχ0 Mχ hχM, add_zero,
      tsum_eq_sum fun e' he' => by rw [show A' e' = 0 from hs' e' he', YMFlow.Lib.Misc.matAct_zero]]
  have hKA'B : ∀ e, ‖KA' e‖ ≤ ∑ e' ∈ s', mx (Kf e e') * ‖A' e'‖ := fun e =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun e' _ => norm_matAct_le _ _)
  have hKA's : Summable fun e => ∑ e' ∈ s', mx (Kf e e') * ‖A' e'‖ :=
    summable_sum fun e' _ => (hcol e').mul_right _
  -- (iii)
  have h3 : Summable fun e => inner ℝ (PA e) (KA e) := by
    refine Summable.of_norm (((hKA's.mul_left BP)).of_nonneg_of_le (fun _ => norm_nonneg _) fun e => ?_)
    rw [hKA, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hPB e) (hKA'B e) (norm_nonneg _) hBP0)
  refine ⟨h1, h2, h3, ?_⟩
  -- `⟨∇χ, KA'⟩ = 0`
  have hgKs : Summable fun e => inner ℝ (χ e.tgt - χ e.1) (KA' e) :=
    Summable.of_norm (((hKA's.mul_left (2 * Mχ))).of_nonneg_of_le (fun _ => norm_nonneg _) fun e => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hgχ e) (hKA'B e) (norm_nonneg _)
        (by linarith)))
  have hgK : ∑' e, inner ℝ (χ e.tgt - χ e.1) (KA' e) = 0 := by
    have hterm : ∀ e' ∈ s', Summable fun e => inner ℝ (χ e.tgt - χ e.1) (matAct (Kf e e') (A' e')) :=
      fun e' _ => Summable.of_norm ((((hcol e').mul_right (2 * Mχ * ‖A' e'‖))).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun e => by
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans ?_
          calc ‖χ e.tgt - χ e.1‖ * ‖matAct (Kf e e') (A' e')‖ ≤ 2 * Mχ * (mx (Kf e e') * ‖A' e'‖) :=
                mul_le_mul (hgχ e) (norm_matAct_le _ _) (norm_nonneg _) (by linarith)
            _ = _ := by ring)
    simp only [KA', inner_sum]
    rw [Summable.tsum_finsetSum hterm]
    refine Finset.sum_eq_zero fun e' _ => ?_
    have hY : Summable fun e => matAct (Kf e' e) (χ e.tgt - χ e.1) :=
      Summable.of_norm (((hrow e').mul_right (2 * Mχ)).of_nonneg_of_le (fun _ => norm_nonneg _) fun e =>
        (norm_matAct_le _ _).trans (mul_le_mul_of_nonneg_left (hgχ e) (mx_nonneg _)))
    have hsw : ∀ e, inner ℝ (χ e.tgt - χ e.1) (matAct (Kf e e') (A' e')) =
        innerSL ℝ (A' e') (matAct (Kf e' e) (χ e.tgt - χ e.1)) := fun e => by
      rw [innerSL_apply_apply, real_inner_comm, YMFlow.Lib.Ward.inner_matAct_left]
      simp only [Kf]
      rw [KfQ0_symm K W0 X hX e e', real_inner_comm]
    rw [tsum_congr hsw, ← (innerSL ℝ (A' e')).map_tsum hY, KfQ0_grad K W0 X hX hKD e' χ hχ0 Mχ hχM,
      map_zero]
  -- `⟨P, KP⟩ = ⟨A', KA'⟩`
  have hA's : Summable fun e => inner ℝ (A' e) (KA' e) :=
    summable_of_ne_finset_zero (s := s') fun e he => by rw [show A' e = 0 from hs' e he, inner_zero_left]
  have hPK : ∑' e, inner ℝ (PA e) (KA e) = ∑ e ∈ s', ∑ e' ∈ s', inner ℝ (A' e) (matAct (Kf e e') (A' e')) := by
    have : ∀ e, inner ℝ (PA e) (KA e) = inner ℝ (A' e) (KA' e) + inner ℝ (χ e.tgt - χ e.1) (KA' e) :=
      fun e => by rw [hKA, hPA, inner_add_left]
    rw [tsum_congr this, hA's.tsum_add hgKs, hgK, add_zero,
      tsum_eq_sum fun e he => by rw [show A' e = 0 from hs' e he, inner_zero_left]]
    exact Finset.sum_congr rfl fun e _ => inner_sum _ _ _
  -- `‖P‖² ≤ ‖A'‖²`
  have hPg : Summable fun e => inner ℝ (PA e) (χ e.tgt - χ e.1) :=
    Summable.of_norm ((hPs.mul_right (2 * Mχ)).of_nonneg_of_le (fun _ => norm_nonneg _) fun e => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgχ e) (norm_nonneg _)))
  have horth : ∑' e, inner ℝ (PA e) (χ e.tgt - χ e.1) = 0 := by
    rw [tsum_congr fun e => by rw [hP e]]
    exact PiA_orth K X So hS A s hA χ hχ0 Mχ hχM
  have hA'2 : Summable fun e => ‖A' e‖ ^ 2 :=
    summable_of_ne_finset_zero (s := s') fun e he => by rw [show A' e = 0 from hs' e he, norm_zero]; ring
  have hle : ∑' e, ‖PA e‖ ^ 2 ≤ ∑ e ∈ s', ‖A' e‖ ^ 2 := by
    have hpt : ∀ e, ‖PA e‖ ^ 2 - 2 * inner ℝ (PA e) (χ e.tgt - χ e.1) ≤ ‖A' e‖ ^ 2 := fun e => by
      have hA'e : A' e = PA e - (χ e.tgt - χ e.1) := by rw [hPA]; abel
      rw [hA'e, norm_sub_sq_real]
      nlinarith [sq_nonneg ‖χ e.tgt - χ e.1‖]
    have := (h2.sub (hPg.mul_left 2)).tsum_le_tsum hpt hA'2
    rw [h2.tsum_sub (hPg.mul_left 2), tsum_mul_left, horth, mul_zero, sub_zero,
      tsum_eq_sum (f := fun e => ‖A' e‖ ^ 2) fun e he => by rw [show A' e = 0 from hs' e he, norm_zero]; ring] at this
    exact this
  have hH := hessGe_lie (hessExpZ K W0 1 0) cg hcg (fun e e' => Kf e e')
    (fun p p' => (KfQ0_eq_hess K W0 X hX p p').symm) A' s' hs' hA'T
  rw [hPK]
  calc cg * ∑' e, ‖PA e‖ ^ 2 ≤ cg * ∑ e ∈ s', ‖A' e‖ ^ 2 := mul_le_mul_of_nonneg_left hle hcg0.le
    _ ≤ _ := hH

/-- **Clause (6)** of x.joint, from x.spin (`𝒦_f𝒟_f = 0` at `X/b²`) and l.criticalfield (i) (the constant). -/
theorem clause6 (K : Construction N ε) (hSpin : M3.Spin.Stmt N ε K) (hC : M2.CriticalField.Stmt N ε K)
    (q : ℕ) (hq : 2 ≤ q) (Fd : M2.PertFlow K q) :
    ∃ cg : ℝ, 0 < cg ∧ ∀ X : Lie N, ‖X‖ = 1 →
      ∀ So, IsGappedLapInv K X So → ∀ (A : Link ℤ → Lie N) (s : Finset (Link ℤ)), (∀ e ∉ s, A e = 0) →
        let PA := (PiCirc K X So).apply 0 A
        let KA := (KfQ K (Fd.Winf 0) X).apply 0 PA
        (∀ e, Summable fun e' => ‖matAct (KfQ K (Fd.Winf 0) X 0 e e') (PA e')‖) ∧
        Summable (fun e => ‖PA e‖ ^ 2) ∧ Summable (fun e => inner ℝ (PA e) (KA e)) ∧
        cg * ∑' e, ‖PA e‖ ^ 2 ≤ ∑' e, inner ℝ (PA e) (KA e) := by
  obtain ⟨cg, hcg0, hcg⟩ := exists_hessGe K hC q (by omega) Fd
  obtain ⟨C, hSp⟩ := hSpin q (by omega) Fd
  refine ⟨cg, hcg0, fun X hX So hS A s hA => ?_⟩
  have hKD := (hSp (fineX K.b X) (norm_fineX_le K X hX)).2.2.1
  exact gap K (Fd.Winf 0) X hX (YMFlow.Lib.Resolvent.KfQ_mul_fineD K _ X hX hKD) cg hcg0 hcg So hS A s hA

end YMFlow.M3.Proofs.Joint

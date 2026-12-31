module

public import YMFlow.Lib.Series.Series01
public import YMFlow.M3.Proofs.Compare.Far
public import YMFlow.M3.Proofs.Compare.EdK

/-!
# l.compare: products with a far kernel

The sums `Σ_s e^{-c|x_s - p|}` over the sites are bounded uniformly in `p` (`sites_tsum_le`). Hence the product of an
exponentially decaying kernel and a family of polynomial growth which vanishes at the displacements below `R` is far
(`far_mul`), and so is its adjoint (`FarR.adj`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

theorem floor_close (y : Dir → ℝ) : enorm4 (y - ptR fun i => ⌊y i⌋) ≤ 2 := by
  have h : ∀ i, (y - ptR fun i => ⌊y i⌋) i ^ 2 ≤ 1 := fun i => by
    simp only [Pi.sub_apply, ptR]
    have h1 := Int.floor_le (y i)
    have h2 := Int.lt_floor_add_one (y i)
    nlinarith
  unfold enorm4 esq
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_four]
  linarith [h 0, h 1, h 2, h 3]

/-- **The lattice sums of an exponential are bounded uniformly in the centre.** -/
theorem sites_tsum_le {S : Type} {dS : SiteData S} (hF : SOk dS) (hE : FinCell dS) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : Dir → ℝ, ∑' s, Real.exp (-(c * enorm4 (dS.pos s - p))) ≤ A := by
  obtain ⟨E, hE⟩ := hE
  choose u e he hs using hE
  have hsp : Summable fun v : Pt ℤ => Real.exp (-(c * enorm4 (ptR v - 0))) := summable_sites sok_pt finCell_pt hc 0
  set f : Pt ℤ × E → ℝ := fun q => Real.exp (2 * c) * Real.exp (-(c * enorm4 (ptR q.1 - 0)))
  have hf : Summable f := by
    have := (hsp.mul_of_nonneg (Summable.of_finite (f := fun _ : E => (1 : ℝ))) (fun _ => (Real.exp_pos _).le)
      fun _ => zero_le_one).mul_left (Real.exp (2 * c))
    refine this.congr fun q => ?_
    simp only [f, mul_one]
  have hf0 : ∀ q, 0 ≤ f q := fun q => by positivity
  refine ⟨∑' q, f q, tsum_nonneg hf0, fun p => ?_⟩
  set z : E → Pt ℤ := fun e' => fun i => ⌊(p - dS.pos e'.1) i⌋
  set i : S → Pt ℤ × E := fun s => (u s - z ⟨e s, he s⟩, ⟨e s, he s⟩)
  have hi : Function.Injective i := fun s s' h => by
    have h2 : (⟨e s, he s⟩ : E) = ⟨e s', he s'⟩ := (Prod.mk.inj h).2
    have h1 : u s - z ⟨e s, he s⟩ = u s' - z ⟨e s', he s'⟩ := (Prod.mk.inj h).1
    rw [h2] at h1
    have h3 : u s = u s' := sub_left_injective h1
    have h4 : e s = e s' := congrArg Subtype.val h2
    rw [← hs s, ← hs s', h3, h4]
  refine le_trans ?_ (tsum_comp_le_tsum_of_inj hf hf0 hi)
  refine (summable_sites hF ⟨E, fun s => ⟨u s, e s, he s, hs s⟩⟩ hc p).tsum_le_tsum (fun s => ?_)
    (hf.comp_injective hi)
  show Real.exp (-(c * enorm4 (dS.pos s - p))) ≤ Real.exp (2 * c) * Real.exp (-(c * enorm4 (ptR (u s - z ⟨e s, he s⟩) - 0)))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hpos : dS.pos s = dS.pos (e s) + ptR (u s) := by conv_lhs => rw [← hs s, hF.pos]
  have hz : ptR (u s - z ⟨e s, he s⟩) - 0 = (dS.pos s - p) + ((p - dS.pos (e s)) - ptR (z ⟨e s, he s⟩)) := by
    rw [hpos]; funext k; simp [ptR]; ring
  have h1 := floor_close (p - dS.pos (e s))
  have h2 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos s - p) ((p - dS.pos (e s)) - ptR (z ⟨e s, he s⟩))
  rw [← hz] at h2
  nlinarith

section Mul

variable {S S' S'' : Type} {dS : SiteData S} {dS' : SiteData S'} {dS'' : SiteData S''}

/-- The symmetric form of the exponential decay of a kernel. -/
@[expose] def SBnd (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ n s s' α β, |F n s s' α β| ≤
    C * (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ K * Real.exp (-(c * enorm4 (dS.pos s - dS'.pos s')))

theorem sbnd_of_bnd {F : TKer N S S'} (h : Bnd dS dS' F) : SBnd dS dS' F := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  refine ⟨c, hc, C, hC, K, fun n s s' α β => ?_⟩
  have h1 := (abs_le_n3 (tl F.lab (s, α) (s', β)) n).trans (h (s, α) (s', β))
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s)]) (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos s')]) K) hC)
    (Real.exp_pos _).le)

/-- A family of polynomial growth which vanishes at the displacements below `R`. -/
@[expose] def CutR (dS : SiteData S) (dS' : SiteData S') (G : ℝ → TKer N S S') : Prop :=
  ∃ C k : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ n s s' α β,
    |G R n s s' α β| ≤ C * R ^ k * (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ K ∧
    (enorm4 (dS.pos s - dS'.pos s') < R → G R n s s' α β = 0)

theorem entry_mul_le (A B : LieEnd N) (α β : LieIdx N) : |(A * B) α β| ≤ ∑ γ, |A α γ| * |B γ β| := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp only [abs_mul]

theorem abs_tsum_le_of {ι : Type} {f g : ι → ℝ} (hg : Summable g) (h : ∀ i, |f i| ≤ g i) :
    |∑' i, f i| ≤ ∑' i, g i := by
  have hf : Summable fun i => |f i| := Summable.of_nonneg_of_le (fun i => abs_nonneg _) h hg
  have h1 := norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)
  simp only [Real.norm_eq_abs] at h1
  exact h1.trans (hf.tsum_le_tsum h hg)

/-- The entry of a product of kernels is at most the sums of the products of the absolute entries. -/
theorem mul_entry_le {F : TKer N S S'} {G : TKer N S' S''} {B : ℝ} {g : S' → ℝ} (hg0 : ∀ s', 0 ≤ g s')
    (hg : Summable g) (hgs : ∑' s', g s' ≤ B) (n : Fin 3) (s : S) (s'' : S'') (α β : LieIdx N) {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ (a b : Fin 3) (s' : S') (γ : LieIdx N), |F a s s' α γ| * |G b s' s'' γ β| ≤ E * g s') :
    |F.mul G n s s'' α β| ≤ 9 * (Fintype.card (LieIdx N) : ℝ) * E * B := by
  set nL : ℝ := (Fintype.card (LieIdx N) : ℝ)
  have hB : 0 ≤ B := (tsum_nonneg hg0).trans hgs
  have hnL : 0 ≤ nL := Nat.cast_nonneg _
  have hab : ∀ a b : Fin 3, |(∑' s', F a s s' * G b s' s'') α β| ≤ nL * E * B := fun a b => by
    by_cases hs : Summable fun s' => F a s s' * G b s' s''
    · have h0 : HasSum (fun s' => (F a s s' * G b s' s'') α β) ((∑' s', F a s s' * G b s' s'') α β) :=
        Pi.hasSum.1 (Pi.hasSum.1 hs.hasSum α) β
      rw [← h0.tsum_eq]
      refine (abs_tsum_le_of (hg.mul_left (nL * E)) fun s' => ?_).trans ?_
      · refine (entry_mul_le _ _ α β).trans ?_
        refine (Finset.sum_le_sum fun γ _ => h a b s' γ).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hgs (mul_nonneg hnL hE)
    · rw [tsum_eq_zero_of_not_summable hs, Matrix.zero_apply, abs_zero]; positivity
  unfold TKer.mul
  simp only [Matrix.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ a b : Fin 3, |(if (a : ℕ) + b = n then ∑' s', F a s s' * G b s' s'' else 0) α β| ≤ nL * E * B :=
    fun a b => by
      split_ifs
      · exact hab a b
      · rw [Matrix.zero_apply, abs_zero]; positivity
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **An exponentially decaying kernel times a family which vanishes below `R` is far.** -/
theorem far_mul (hF : SOk dS') (hE : FinCell dS') {F : TKer N S S'} (hD : SBnd dS dS' F) {G : ℝ → TKer N S' S''}
    (hG : CutR dS' dS'' G) : FarR dS dS'' fun R => F.mul (G R) := by
  obtain ⟨c, hc, CF, hCF, KF, hFb⟩ := hD
  obtain ⟨CG, k, hCG, KG, hGb⟩ := hG
  obtain ⟨A₁, hA₁, hA₁b⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, 0 ≤ d → (1 + d) ^ (KF + KG) * Real.exp (-(c * d)) ≤ A * Real.exp (-(c / 2 * d)) :=
    ⟨_, YMFlow.Lib.Series.powA_nonneg (KF + KG) hc, fun _ hd => YMFlow.Lib.Series.pow_exp_le (KF + KG) hc hd⟩
  obtain ⟨A₂, hA₂, hA₂b⟩ := sites_tsum_le hF hE (show 0 < c / 4 by positivity)
  set nL : ℝ := (Fintype.card (LieIdx N) : ℝ)
  refine ⟨c / 4, by positivity, 9 * nL * (2 ^ KF * CF * CG * A₁) * A₂, k, by positivity, KF + KG, fun R hR n s s'' α β => ?_⟩
  set Y := 1 + enorm4 (dS.pos s) + enorm4 (dS''.pos s'')
  set m := max 0 (R - enorm4 (dS.pos s - dS''.pos s''))
  have hY : 1 ≤ Y := by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s), YMFlow.Lib.Misc.enorm4_nonneg (dS''.pos s'')]
  have hR0 : 0 < R := by linarith
  set g : S' → ℝ := fun s' => Real.exp (-(c / 4 * enorm4 (dS'.pos s' - dS.pos s)))
  have hg : Summable g := summable_sites hF hE (show 0 < c / 4 by positivity) (dS.pos s)
  have hgs : ∑' s', g s' ≤ A₂ := hA₂b (dS.pos s)
  have hE0 : 0 ≤ 2 ^ KF * CF * CG * A₁ * R ^ k * Y ^ (KF + KG) * Real.exp (-(c / 4 * m)) := by positivity
  have key : ∀ (a b : Fin 3) (s' : S') (γ : LieIdx N), |F a s s' α γ| * |G R b s' s'' γ β| ≤
      (2 ^ KF * CF * CG * A₁ * R ^ k * Y ^ (KF + KG) * Real.exp (-(c / 4 * m))) * g s' := fun a b s' γ => by
    have h1 := hFb a s s' α γ
    obtain ⟨h2, h3⟩ := hGb R hR b s' s'' γ β
    set d := enorm4 (dS.pos s - dS'.pos s')
    have hd0 : 0 ≤ d := YMFlow.Lib.Misc.enorm4_nonneg _
    by_cases hcut : enorm4 (dS'.pos s' - dS''.pos s'') < R
    · rw [h3 hcut, abs_zero, mul_zero]; exact mul_nonneg hE0 (Real.exp_pos _).le
    push Not at hcut
    have t1 := enorm4_tri (dS'.pos s') (dS.pos s) (dS''.pos s'')
    have t2 : enorm4 (dS'.pos s' - dS.pos s) = d := YMFlow.Lib.Misc.enorm4_sub_comm _ _
    have hm : m ≤ d := max_le hd0 (by linarith)
    have hm0 : 0 ≤ m := le_max_left _ _
    have t3 := enorm4_tri (dS'.pos s') (dS.pos s) 0
    simp only [sub_zero] at t3
    rw [t2] at t3
    have e0 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s)
    have e1 := YMFlow.Lib.Misc.enorm4_nonneg (dS''.pos s'')
    have e2 := YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos s')
    have hYe : Y = 1 + enorm4 (dS.pos s) + enorm4 (dS''.pos s'') := rfl
    have hYd := mul_le_mul_of_nonneg_right hY hd0
    have hp1 : (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ KF ≤ 2 ^ KF * Y ^ KF * (1 + d) ^ KF := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
    have hp2 : (1 + enorm4 (dS'.pos s') + enorm4 (dS''.pos s'')) ^ KG ≤ Y ^ KG * (1 + d) ^ KG := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
    have hA := hA₁b d hd0
    have hex : Real.exp (-(c / 2 * d)) ≤ Real.exp (-(c / 4 * m)) * g s' := by
      simp only [g, t2]
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have hRk : 0 ≤ R ^ k := Real.rpow_nonneg hR0.le k
    calc |F a s s' α γ| * |G R b s' s'' γ β|
        ≤ (CF * (2 ^ KF * Y ^ KF * (1 + d) ^ KF) * Real.exp (-(c * d))) * (CG * R ^ k * (Y ^ KG * (1 + d) ^ KG)) := by
          refine mul_le_mul (h1.trans ?_) (h2.trans ?_) (abs_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hCF) (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_left hp2 (mul_nonneg hCG hRk)
      _ = 2 ^ KF * CF * CG * R ^ k * Y ^ (KF + KG) * ((1 + d) ^ (KF + KG) * Real.exp (-(c * d))) := by
          rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ KF * CF * CG * R ^ k * Y ^ (KF + KG) * (A₁ * Real.exp (-(c / 2 * d))) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ 2 ^ KF * CF * CG * R ^ k * Y ^ (KF + KG) * (A₁ * (Real.exp (-(c / 4 * m)) * g s')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex hA₁) (by positivity)
      _ = _ := by ring
  have := mul_entry_le (fun s' => (Real.exp_pos _).le) hg hgs n s s'' α β hE0 key
  calc |F.mul (G R) n s s'' α β| ≤ 9 * nL * (2 ^ KF * CF * CG * A₁ * R ^ k * Y ^ (KF + KG) * Real.exp (-(c / 4 * m))) * A₂ :=
        this
    _ = _ := by ring

end Mul

end YMFlow.M3.Proofs.Compare

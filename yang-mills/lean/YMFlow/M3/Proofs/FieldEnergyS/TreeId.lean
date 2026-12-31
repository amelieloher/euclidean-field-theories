module

public import YMFlow.M3.Proofs.FieldEnergyS.InsT
public import YMFlow.M3.Proofs.FieldEnergyS.CellV
public import YMFlow.Lib.Critical.RY6

/-!
# l.fieldenergy, Part B: the coefficients of `𝒢^𝒯` at `A^{(1)}` are those of the recursion (B:29, B:57)

Kernels `T_n`, `n ≤ 2`, with bounded columns and `Σ_{p+q=n} H_pT_q = δ_{n0}` on the free labels, `H_p` the coefficients
of the second derivative, are the kernels `treeInvCoef` (`tree_unique`): multiply by `𝒢^{[0]}` and exchange the sums.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N b : ℕ}

/-- The rows of a kernel applied to bounded functions. -/
theorem PD.row {A : FreeLinkZ b N → FreeLinkZ b N → ℝ} (hA : PD A) : ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧
    ∀ p, Summable (fun p' => |A p p'|) ∧ ∑' p', |A p p'| ≤ C * (1 + (pdist (xp p) 0 : ℝ)) ^ M := by
  obtain ⟨D, M, a, hD, ha, h⟩ := hA
  refine ⟨D * (YMFlow.Lib.Critical.cF N * YMFlow.Lib.Series.sumS 0 a), M,
    mul_nonneg hD (mul_nonneg (cF_nonneg N) (YMFlow.Lib.Series.sumS_nonneg 0 a)), fun p => ?_⟩
  have h1 := sumF (b := b) (N := N) (fun y => by positivity) (YMFlow.Lib.Series.summable_row ha 0 (xp p))
  rw [YMFlow.Lib.Series.tsum_row] at h1
  set E := D * (1 + (pdist (xp p) 0 : ℝ)) ^ M
  have hE : 0 ≤ E := by positivity
  have h2 : ∀ p', |A p p'| ≤ E * ((1 + (pdist (xp p) (xp p') : ℝ)) ^ 0 * Real.exp (-(a * pdist (xp p) (xp p')))) :=
    fun p' => by rw [pow_zero, one_mul]; exact h p p'
  have hs : Summable fun p' => |A p p'| := (h1.1.mul_left E).of_nonneg_of_le (fun _ => abs_nonneg _) h2
  refine ⟨hs, (hs.tsum_le_tsum h2 (h1.1.mul_left E)).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left h1.2 hE).trans (le_of_eq (by ring))

theorem PD.row_bdd {A : FreeLinkZ b N → FreeLinkZ b N → ℝ} (hA : PD A) {f : FreeLinkZ b N → ℝ} {B : ℝ}
    (hf : ∀ p, |f p| ≤ B) (p : FreeLinkZ b N) : Summable fun p' => A p p' * f p' := by
  obtain ⟨C, M, -, h⟩ := hA.row
  refine Summable.of_norm_bounded ((h p).1.mul_right B) fun p' => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf p') (abs_nonneg _)

/-- Polynomial growth against a kernel. -/
theorem PD.row_pow {A : FreeLinkZ b N → FreeLinkZ b N → ℝ} (hA : PD A) (M : ℕ) (p : FreeLinkZ b N) :
    Summable fun p' => |A p p'| * (1 + (pdist (xp p') 0 : ℝ)) ^ M := by
  obtain ⟨D, M', a, hD, ha, h⟩ := hA
  have h1 := (sumF (b := b) (N := N) (fun y => by positivity) (YMFlow.Lib.Series.summable_row ha M (xp p))).1
  set E := D * (1 + (pdist (xp p) 0 : ℝ)) ^ M' * (1 + (pdist (xp p) 0 : ℝ)) ^ M
  refine (h1.mul_left E).of_nonneg_of_le (fun _ => by positivity) fun p' => ?_
  have h2 : (1 + (pdist (xp p') 0 : ℝ)) ≤ (1 + (pdist (xp p) 0 : ℝ)) * (1 + (pdist (xp p) (xp p') : ℝ)) := by
    have h3 := YMFlow.Lib.LatticeSym.pdist_triangle (xp p') (xp p) 0
    rw [YMFlow.Lib.LatticeSym.pdist_comm' (xp p') (xp p)] at h3
    have h4 : (pdist (xp p') 0 : ℝ) ≤ pdist (xp p) (xp p') + pdist (xp p) 0 := by exact_mod_cast h3
    have h5 : (0 : ℝ) ≤ pdist (xp p) 0 := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ pdist (xp p) (xp p') := Nat.cast_nonneg _
    nlinarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 M
  rw [mul_pow] at h3
  calc |A p p'| * (1 + (pdist (xp p') 0 : ℝ)) ^ M ≤
        (D * (1 + (pdist (xp p) 0 : ℝ)) ^ M' * Real.exp (-(a * pdist (xp p) (xp p')))) *
          ((1 + (pdist (xp p) 0 : ℝ)) ^ M * (1 + (pdist (xp p) (xp p') : ℝ)) ^ M) :=
        mul_le_mul (h p p') h3 (by positivity) (by positivity)
    _ = _ := by ring

/-- The exchange of two sums. -/
theorem tsum_assoc {I : Type} {g f w : I → ℝ} {h : I → I → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B)
    (hs : ∀ p, Summable fun q => |h p q|) (hw : ∀ p, ∑' q, |h p q| ≤ w p) (hg : Summable fun p => |g p| * w p) :
    ∑' p, g p * ∑' q, h p q * f q = ∑' q, (∑' p, g p * h p q) * f q := by
  have h0 : 0 ≤ fun x : I × I => |g x.1| * |h x.1 x.2| * B := fun x =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
  have a1 : ∀ p, Summable fun q => |g p| * |h p q| * B := fun p => ((hs p).mul_left _).mul_right _
  have a2 : Summable fun p => |g p| * (∑' q, |h p q|) * B :=
    (hg.of_nonneg_of_le (fun p => mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _))
      fun p => mul_le_mul_of_nonneg_left (hw p) (abs_nonneg _)).mul_right B
  have a3 : Summable fun p => ∑' q, |g p| * |h p q| * B := a2.congr fun p => by rw [tsum_mul_right, tsum_mul_left]
  have h1 : Summable fun x : I × I => |g x.1| * |h x.1 x.2| * B := (summable_prod_of_nonneg h0).2 ⟨a1, a3⟩
  have h2 : Summable fun x : I × I => g x.1 * h x.1 x.2 * f x.2 :=
    Summable.of_norm_bounded h1 fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h3 : ∀ p, g p * ∑' q, h p q * f q = ∑' q, g p * h p q * f q := fun p => by
    rw [← tsum_mul_left]; exact tsum_congr fun q => by ring
  simp only [h3, ← tsum_mul_right]
  exact (Summable.tsum_comm (f := fun p q => g p * h p q * f q) h2).symm

/-- `(GH)f = G(Hf)` for bounded `f`. -/
theorem PD.assoc {G H : FreeLinkZ b N → FreeLinkZ b N → ℝ} (hG : PD G) (hH : PD H) {f : FreeLinkZ b N → ℝ} {B : ℝ}
    (hf : ∀ p, |f p| ≤ B) (p : FreeLinkZ b N) :
    ∑' p', G p p' * ∑' q, H p' q * f q = ∑' q, (∑' p', G p p' * H p' q) * f q := by
  obtain ⟨C, M, hC, h⟩ := hH.row
  refine tsum_assoc ((abs_nonneg _).trans (hf p)) hf (fun p' => (h p').1) (fun p' => (h p').2) ?_
  exact ((hG.row_pow M p).mul_left C).congr fun p' => by ring

section Tree

variable {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N}
  {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem G0_left (hG0 : IsTreeInv0 K W0 X G0) (p q : FreeLinkZ K.b N) :
    ∑' p', G0 p p' * hessCoefT K W0 X 0 p' q = if p = q then 1 else 0 := by
  have h := hG0.2.2.2.2 p q
  have h2 : ((∑' p', G0 p p' * hessCoefT K W0 X 0 p' q : ℝ) : ℂ) = ((if p = q then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul]
    rw [h]; split_ifs <;> simp
  exact_mod_cast h2

/-- **Uniqueness of the recursion.** -/
theorem tree_unique (hX : ‖X‖ = 1) (hG0 : IsTreeInv0 K W0 X G0) {t : ℕ → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (q : FreeLinkZ K.b N) {B : ℝ} (hB : ∀ n ≤ 2, ∀ p, |t n p q| ≤ B)
    (hr : ∀ n ≤ 2, ∀ p, ∑ k ∈ Finset.range (n + 1), ∑' p', hessCoefT K W0 X k p p' * t (n - k) p' q =
      if n = 0 ∧ p = q then 1 else 0) :
    ∀ n ≤ 2, ∀ p, t n p q = treeInvCoef K W0 X G0 n p q := by
  have hG := G0_PD K W0 X hG0
  have key : ∀ n ≤ 2, ∀ p, t n p q = ∑' p', G0 p p' * ∑' p'', hessCoefT K W0 X 0 p' p'' * t n p'' q := by
    intro n hn p
    rw [hG.assoc (hessCoefT_PD K W0 X hX 0) (hB n hn) p]
    simp only [G0_left hG0, ite_mul, one_mul, zero_mul]
    rw [tsum_ite_eq' p fun q' => t n q' q]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn p
    rw [key n hn p]
    rcases n with _ | n
    · have h0 : ∀ p', ∑' p'', hessCoefT K W0 X 0 p' p'' * t 0 p'' q = if p' = q then 1 else 0 := fun p' => by
        simpa using hr 0 (by norm_num) p'
      simp only [h0, mul_ite, mul_one, mul_zero]
      rw [tsum_ite_eq, treeInvCoef_zero]
    · have h0 : ∀ p', ∑' p'', hessCoefT K W0 X 0 p' p'' * t (n + 1) p'' q =
          -∑ k : Fin (n + 1), ∑' p''', hessCoefT K W0 X ((k : ℕ) + 1) p' p''' * treeInvCoef K W0 X G0 (n - k) p''' q :=
        fun p' => by
        have h1 := hr (n + 1) hn p'
        rw [Finset.sum_range_succ', if_neg (by omega), Finset.sum_range] at h1
        have h2 : ∀ k : Fin (n + 1), ∑' p'', hessCoefT K W0 X ((k : ℕ) + 1) p' p'' * t (n + 1 - ((k : ℕ) + 1)) p'' q =
            ∑' p''', hessCoefT K W0 X ((k : ℕ) + 1) p' p''' * treeInvCoef K W0 X G0 (n - k) p''' q := fun k => by
          refine tsum_congr fun p'' => ?_
          rw [show n + 1 - ((k : ℕ) + 1) = n - k by omega, ih (n - k) (by omega) (by omega) p'']
        simp only [h2] at h1
        rw [Nat.sub_zero] at h1
        linarith
      simp only [h0, mul_neg]
      rw [tsum_neg, treeInvCoef_succ]

/-- The sum over the labels of a function which vanishes off the free labels. -/
theorem tsum_free {f : FLab N → ℝ} (hf : ∀ i, inTree b i.1 → f i = 0) : ∑' i, f i = ∑' p : FreeLinkZ b N, f p.1 :=
  (tsum_subtype_eq_of_support_subset (f := f) (s := {i | ¬ inTree b i.1}) fun i hi h => hi (hf i h)).symm

/-- **The coefficients are those of `treeInvExt`.** -/
theorem tree_ident (hX : ‖X‖ = 1) (hG0 : IsTreeInv0 K W0 X G0) {T H : ℕ → FLab N → FLab N → ℝ}
    (hT : ∀ n i j, ¬ (¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1) → T n i j = 0)
    (hH : ∀ n ≤ 2, ∀ p p' : FreeLinkZ K.b N, H n p.1 p'.1 = hessCoefT K W0 X n p p')
    (hB : ∀ j, ∃ B : ℝ, ∀ n ≤ 2, ∀ i, |T n i j| ≤ B) (hr : ∀ n ≤ 2, ∀ i k, YMFlow.Lib.Critical.cv H T n i k = YMFlow.Lib.Critical.oneF (inTree K.b) n i k) :
    ∀ n ≤ 2, ∀ i j, T n i j = treeInvExt K W0 X G0 n i j := by
  intro n hn i j
  unfold treeInvExt
  split_ifs with hf
  swap
  · exact hT n i j hf
  obtain ⟨B, hB⟩ := hB j
  refine tree_unique hX hG0 (t := fun n p p' => T n p.1 p'.1) ⟨j, hf.2⟩ (B := B) (fun n hn p => hB n hn p.1) ?_ n hn
    ⟨i, hf.1⟩
  intro n hn p
  have h1 := hr n hn p.1 j
  unfold YMFlow.Lib.Critical.cv at h1
  have h2 : ∀ q : FLab N, (∑ x ∈ Finset.antidiagonal n, H x.1 p.1 q * T x.2 q j) =
      ∑ k ∈ Finset.range (n + 1), H k p.1 q * T (n - k) q j := fun q =>
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => H a p.1 q * T b q j) n
  simp only [h2] at h1
  rw [tsum_free (b := K.b) fun q hq => Finset.sum_eq_zero fun k _ => by rw [hT _ q j fun x => x.1 hq, mul_zero]] at h1
  have h3 : ∀ k ∈ Finset.range (n + 1), Summable fun q : FreeLinkZ K.b N => H k p.1 q.1 * T (n - k) q.1 j := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    simp only [hH k (by omega)]
    exact (hessCoefT_PD K W0 X hX k).row_bdd (fun q => hB (n - k) (by omega) q.1) p
  rw [Summable.tsum_finsetSum h3] at h1
  refine (Finset.sum_congr rfl fun k hk => tsum_congr fun q => ?_).trans (h1.trans ?_)
  · have hk' := Finset.mem_range.1 hk
    rw [hH k (by omega)]
  · unfold YMFlow.Lib.Critical.oneF
    have e : (n = 0 ∧ p.1 = j ∧ ¬ inTree K.b p.1.1) ↔ (n = 0 ∧ p = ⟨j, hf.2⟩) :=
      ⟨fun x => ⟨x.1, Subtype.ext x.2.1⟩, fun x => ⟨x.1, congrArg Subtype.val x.2, p.2⟩⟩
    by_cases hx : n = 0 ∧ p = ⟨j, hf.2⟩
    · rw [if_pos (e.2 hx), if_pos hx]
    · rw [if_neg fun y => hx (e.1 y), if_neg hx]

/-- The limit of the second derivative at `A^{(1)}`. -/
theorem hZJ_A1 (Hc : HaarChart N) (hX : ‖X‖ = 1) {n : ℕ} (hn : n ≤ 2) (p p' : FreeLinkZ K.b N) :
    YMFlow.Lib.Critical.hZJ K W0 (YMFlow.Lib.Critical.uA (magA1 X)) (YMFlow.Lib.Critical.uA (YMFlow.Lib.Taylor.aT K.b X)) n p.1 p'.1 = hessCoefT K W0 X n p p' := by
  unfold YMFlow.Lib.Critical.hZJ
  rw [if_pos ⟨p.2, p'.2⟩, YMFlow.Lib.Critical.phi_A1 Hc K W0 hX hn]
  unfold hessCoefT YMFlow.Lib.Critical.phiD critHessZ
  congr 1

end Tree

/-! ## Bounded columns -/

theorem col_bdd {L : ℕ → ℕ+} {I I' : Type} {J J' : ℕ → Type} {S : YMFlow.Lib.Critical.Sys L I J} {S' : YMFlow.Lib.Critical.Sys L I' J'} {a θ M : ℝ}
    {t : ∀ m, ℕ → J m → J' m → ℝ} {u : ℕ → I → I' → ℝ} (h : YMFlow.Lib.Critical.Dec S S' a θ M t) (hc : YMFlow.Lib.Critical.Cvg S S' t u) (hθ : 0 ≤ θ)
    (hM : 0 ≤ M) (ha : 2 * M * θ ≤ a) (j : I') : ∃ B : ℝ, ∀ n ≤ 2, ∀ i, |u n i j| ≤ B := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D * Real.exp (M * θ * (pdist (S'.pos j) 0 : ℝ)), fun n hn i => ?_⟩
  refine le_of_tendsto (hc n hn i j).abs ?_
  filter_upwards [h] with m hm
  refine (hm n hn _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD)
  have h1 := YMFlow.Lib.Critical.nT_le_add S' S m (S'.pr m j) (S.pr m i)
  have h2 := YMFlow.Lib.Critical.dT_comm S S' m (S.pr m i) (S'.pr m j)
  have h3 := YMFlow.Lib.Critical.dT_nonneg S S' m (S.pr m i) (S'.pr m j)
  have h4 := S'.nT_pr_le m j
  rw [← h2] at h1
  have h5 : M * θ * (S.nT m (S.pr m i) + YMFlow.Lib.Critical.dT S S' m (S.pr m i) (S'.pr m j)) ≤
      M * θ * ((pdist (S'.pos j) 0 : ℝ) + 2 * YMFlow.Lib.Critical.dT S S' m (S.pr m i) (S'.pr m j)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 := mul_le_mul_of_nonneg_right ha h3
  linarith

end YMFlow.M3.Proofs.FieldEnergyS

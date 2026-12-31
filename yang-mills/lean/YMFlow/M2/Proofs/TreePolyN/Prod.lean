module

public import YMFlow.M2.Proofs.TreePolyN.Theta
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Taylor.Taylor03

/-!
# TreePolyN: products of the coordinate series over tuples of slots (12:81)

`tprod u` is the Cauchy product of `l` sequences of word polynomials; `Th y K` is the coefficient of
`s^K` of `Π_i ⟪u_{α_i}, 𝒲^s(A)_{e_i}⟫` for `y = ((e_i, α_i))_i`, homogeneous of degree `K + l`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-- Real word polynomials. -/
abbrev KR (N : ℕ) := MonoidAlgebra ℝ (Word N)

/-- The Cauchy product of `l` sequences. -/
def tprod : {l : ℕ} → (Fin l → ℕ → KR N) → ℕ → KR N
  | 0, _ => fun K => if K = 0 then 1 else 0
  | _ + 1, u => cprod (u 0) (tprod fun i => u i.succ)

theorem tprod_zero (u : Fin 0 → ℕ → KR N) (K : ℕ) : tprod u K = if K = 0 then 1 else 0 := rfl

theorem tprod_succ {l : ℕ} (u : Fin (l + 1) → ℕ → KR N) (K : ℕ) :
    tprod u K = cprod (u 0) (tprod fun i => u i.succ) K := rfl

theorem Nw_one {φ : Lib.Taylor.Slot N → ℝ} : Nw φ (1 : KR N) = 1 := by
  rw [MonoidAlgebra.one_def, Nw_single, norm_one, map_one, one_mul]

theorem tprod_Nw {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∀ {l : ℕ} (u : Fin l → ℕ → KR N), (∀ i, Summable fun k => Nw φ (u i k)) →
      Summable (fun K => Nw φ (tprod u K)) ∧
        ∑' K, Nw φ (tprod u K) ≤ ∏ i, ∑' k, Nw φ (u i k)
  | 0, u, _ => by
    have e : (fun K => Nw φ (tprod u K)) = fun K => if K = 0 then 1 else 0 := by
      funext K
      rw [tprod_zero]
      split_ifs
      · exact Nw_one
      · exact Nw_zero
    rw [e]
    exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable, by rw [(hasSum_ite_eq 0 (1 : ℝ)).tsum_eq]; simp⟩
  | l + 1, u, hu => by
    obtain ⟨h1, h2⟩ := tprod_Nw hφ (fun i => u i.succ) fun i => hu i.succ
    obtain ⟨h3, h4⟩ := cprod_summable hφ (hu 0) h1
    refine ⟨h3, ?_⟩
    rw [Fin.prod_univ_succ]
    exact h4.trans (mul_le_mul_of_nonneg_left h2 (tsum_nonneg fun _ => Nw_nonneg hφ _))

theorem tprod_hasSum {φ ψ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, |ψ x| ≤ φ x) :
    ∀ {l : ℕ} (u : Fin l → ℕ → KR N), (∀ i, Summable fun k => Nw φ (u i k)) →
      ∀ a : Fin l → ℝ, (∀ i, HasSum (fun k => ev ψ (u i k)) (a i)) →
        HasSum (fun K => ev ψ (tprod u K)) (∏ i, a i)
  | 0, u, _, a, _ => by
    have e : (fun K => ev ψ (tprod u K)) = fun K => if K = 0 then 1 else 0 := by
      funext K
      rw [tprod_zero]
      split_ifs
      · exact map_one _
      · exact map_zero _
    rw [e, Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_ite_eq 0 (1 : ℝ)
  | l + 1, u, hu, a, ha => by
    have h1 := tprod_hasSum hφ hψ (fun i => u i.succ) (fun i => hu i.succ) (fun i => a i.succ)
      fun i => ha i.succ
    have h2 := (tprod_Nw hφ (fun i => u i.succ) fun i => hu i.succ).1
    rw [Fin.prod_univ_succ]
    exact cprod_hasSum hψ (hu 0) h2 (ha 0) h1

theorem cprod_smul (s : ℝ) (f g : ℕ → KR N) (m : ℕ) :
    cprod (fun k => s ^ k • f k) (fun k => s ^ k • g k) m = s ^ m • cprod f g m := by
  unfold cprod
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [smul_mul_smul_comm, ← pow_add, hp]

theorem tprod_smul (s : ℝ) :
    ∀ {l : ℕ} (u : Fin l → ℕ → KR N) (K : ℕ),
      tprod (fun i k => s ^ k • u i k) K = s ^ K • tprod u K
  | 0, u, K => by
    rw [tprod_zero, tprod_zero]
    split_ifs with h
    · rw [h, pow_zero, one_smul]
    · rw [smul_zero]
  | l + 1, u, K => by
    rw [tprod_succ, tprod_succ]
    have e : (tprod fun i (k : ℕ) => s ^ k • u i.succ k) = fun k => s ^ k • tprod (fun i => u i.succ) k :=
      funext fun k => tprod_smul s (fun i => u i.succ) k
    rw [e]
    exact cprod_smul s _ _ K

theorem cprod_hom' {a b : ℕ} {f g : ℕ → KR N} (hf : ∀ m, Hom (m + a) (f m))
    (hg : ∀ m, Hom (m + b) (g m)) (m : ℕ) : Hom (m + (a + b)) (cprod f g m) := by
  refine Hom.sum _ fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have := (hf p.1).mul (hg p.2)
  rwa [show p.1 + a + (p.2 + b) = m + (a + b) by omega] at this

theorem tprod_hom : ∀ {l : ℕ} (u : Fin l → ℕ → KR N), (∀ i k, Hom (k + 1) (u i k)) →
    ∀ K, Hom (K + l) (tprod u K)
  | 0, u, _, K => by
    rw [tprod_zero]
    split_ifs with h
    · subst h; exact Hom.one
    · exact Hom.zero _
  | l + 1, u, hu, K => by
    rw [tprod_succ]
    have := cprod_hom' (a := 1) (b := l) (hu 0) (tprod_hom (fun i => u i.succ) fun i => hu i.succ) K
    rwa [show K + (1 + l) = K + (l + 1) by omega] at this

theorem Lett.mono {S T : Set (Lib.Taylor.Slot N)} {κ : KR N} (h : Lett S κ) (hST : S ⊆ T) : Lett T κ :=
  fun w hw x hx => hST (h w hw x hx)

theorem tprod_lett {S : Set (Lib.Taylor.Slot N)} : ∀ {l : ℕ} (u : Fin l → ℕ → KR N), (∀ i k, Lett S (u i k)) →
    ∀ K, Lett S (tprod u K)
  | 0, u, _, K => by
    rw [tprod_zero]
    split_ifs
    · exact Lett.one S
    · exact Lett.zero S
  | l + 1, u, hu, K => by
    rw [tprod_succ]
    exact cprod_lett (hu 0) (tprod_lett (fun i => u i.succ) fun i => hu i.succ) K

/-! ## The coefficients `Θ_{y,K}` -/

/-- `Θ_{y,K}`: the coefficient of `s^K` of `Π_i ⟪u_{α_i}, 𝒲^s(A)_{e_i}⟫`. -/
def Th {l : ℕ} (y : Fin l → Lib.Taylor.Slot N) : ℕ → KR N := tprod fun i => theta (y i)

theorem Th_hom {l : ℕ} (y : Fin l → Lib.Taylor.Slot N) (K : ℕ) : Hom (K + l) (Th y K) :=
  tprod_hom _ (fun i k => theta_hom (y i) k) K

/-- The letters of `Θ_{y,K}` lie on the loops of the links of `y`. -/
theorem Th_lett {l : ℕ} (y : Fin l → Lib.Taylor.Slot N) (K : ℕ) :
    Lett {x : Lib.Taylor.Slot N | ∃ i, ∃ a ∈ Lib.OneStep.loopL (y i).1.1 (y i).1.2, x.1 = a.1} (Th y K) :=
  tprod_lett _ (fun i k => (theta_lett (y i) k).mono fun x hx => by
    obtain ⟨a, ha, h⟩ := hx
    exact ⟨i, a, ha, h⟩) K

theorem sigL_mono {φ φ' : Lib.Taylor.Slot N → ℝ} (h0 : ∀ x, 0 ≤ φ x) (h : ∀ x, φ x ≤ φ' x) (z : Pt ℤ)
    (i : Dir) : sigL φ z i ≤ sigL φ' z i :=
  List.sum_le_sum fun _ _ => Nw_mono h0 h _

/-- The sizes of the coefficients `Θ_{y,K}`. -/
theorem Th_sum_le {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) {t : ℝ} (ht : 0 < t) {l : ℕ}
    (y : Fin l → Lib.Taylor.Slot N) (hσ : ∀ i, sigL (fun x => t * φ x) (y i).1.1 (y i).1.2 ≤ 1 / 4) :
    Summable (fun K => t ^ K * Nw φ (Th y K)) ∧ ∑' K, t ^ K * Nw φ (Th y K) ≤ (CL N / t) ^ l := by
  have htφ : ∀ x, 0 ≤ t * φ x := fun x => mul_nonneg ht.le (hφ x)
  have hsc : ∀ (m : ℕ) (κ : KR N), Hom m κ → Nw (fun x => t * φ x) κ = t ^ m * Nw φ κ :=
    fun m κ h => Nw_scale h t
  have hu : ∀ i, Summable fun k => Nw (fun x => t * φ x) (theta (y i) k) := by
    intro i
    have := ((theta_sum_le hφ ht (y i) (hσ i)).1).mul_left t
    refine this.congr fun k => ?_
    rw [hsc _ _ (theta_hom _ k), pow_succ]
    ring
  have hb : ∀ i, ∑' k, Nw (fun x => t * φ x) (theta (y i) k) ≤ CL N := by
    intro i
    have h := theta_sum_le hφ ht (y i) (hσ i)
    have e : ∀ k, Nw (fun x => t * φ x) (theta (y i) k) = t * (t ^ k * Nw φ (theta (y i) k)) := by
      intro k
      rw [hsc _ _ (theta_hom _ k), pow_succ]
      ring
    simp only [e]
    rw [tsum_mul_left]
    calc t * ∑' k, t ^ k * Nw φ (theta (y i) k) ≤ t * (CL N / t) :=
          mul_le_mul_of_nonneg_left h.2 ht.le
      _ = CL N := by field_simp
  obtain ⟨hs, hle⟩ := tprod_Nw htφ (fun i => theta (y i)) hu
  have e2 : ∀ K, Nw (fun x => t * φ x) (Th y K) = t ^ l * (t ^ K * Nw φ (Th y K)) := by
    intro K
    rw [hsc _ _ (Th_hom y K), pow_add]
    ring
  have htl : 0 < t ^ l := pow_pos ht l
  have hs' : Summable fun K => t ^ K * Nw φ (Th y K) := by
    have := hs.mul_left (t ^ l)⁻¹
    refine this.congr fun K => ?_
    simp only [Th] at e2
    rw [e2, ← mul_assoc, inv_mul_cancel₀ htl.ne', one_mul]
    rfl
  refine ⟨hs', ?_⟩
  have hprod : ∏ i, ∑' k, Nw (fun x => t * φ x) (theta (y i) k) ≤ CL N ^ l := by
    calc ∏ i, ∑' k, Nw (fun x => t * φ x) (theta (y i) k) ≤ ∏ _i : Fin l, CL N :=
          Finset.prod_le_prod (fun i _ => tsum_nonneg fun _ => Nw_nonneg htφ _) fun i _ => hb i
      _ = CL N ^ l := by simp
  have h3 : t ^ l * ∑' K, t ^ K * Nw φ (Th y K) ≤ CL N ^ l := by
    rw [← tsum_mul_left]
    simp only [Th] at e2 ⊢
    simp only [← e2]
    exact hle.trans hprod
  rw [div_pow, le_div_iff₀ htl, mul_comm]
  exact h3

/-- The expansion of `Π_i ⟪u_{α_i}, 𝒲^s(A)_{e_i}⟫` in powers of `s`. -/
theorem prod_coord_hasSum (A : Field ℤ (Lie N)) {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hA : ∀ x, |Lib.Taylor.coord A x| ≤ φ x) {t : ℝ} (ht : 0 < t) {l : ℕ} (y : Fin l → Lib.Taylor.Slot N)
    (hσ : ∀ i, sigL (fun x => t * φ x) (y i).1.1 (y i).1.2 ≤ 1 / 4) (s : ℝ) (hs : |s| ≤ t) :
    HasSum (fun K => s ^ K * ev (Lib.Taylor.coord A) (Th y K)) (∏ i, Lib.Taylor.coord (Wfill s A) (y i)) := by
  have hσ' : ∀ i, sigL (fun x => |s| * φ x) (y i).1.1 (y i).1.2 ≤ 1 / 4 := fun i =>
    (sigL_mono (fun x => mul_nonneg (abs_nonneg s) (hφ x))
      (fun x => mul_le_mul_of_nonneg_right hs (hφ x)) _ _).trans (hσ i)
  have hu : ∀ i, Summable fun k => Nw φ (s ^ k • theta (y i) k) := by
    intro i
    refine Summable.of_nonneg_of_le (fun k => Nw_nonneg hφ _) (fun k => ?_)
      (theta_sum_le hφ ht (y i) (hσ i)).1
    refine (Nw_smul _ _).trans ?_
    rw [abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs k) (Nw_nonneg hφ _)
  have ha : ∀ i, HasSum (fun k => ev (Lib.Taylor.coord A) (s ^ k • theta (y i) k)) (Lib.Taylor.coord (Wfill s A) (y i)) := by
    intro i
    have := coord_Wfill_hasSum A hφ hA s (y i) (hσ' i)
    refine this.congr_fun fun k => ?_
    rw [ev_smul, smul_eq_mul]
  have h := tprod_hasSum hφ hA (fun i k => s ^ k • theta (y i) k) hu _ ha
  refine h.congr_fun fun K => ?_
  simp only [Th]
  rw [tprod_smul, ev_smul, smul_eq_mul]

end YMFlow.M2.Proofs.TreePolyN

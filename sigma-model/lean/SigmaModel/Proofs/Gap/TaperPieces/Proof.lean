module

public import SigmaModel.Statements.Gap.OverlapTrial
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.List.GetD

/-!
# `GapTaperPieces`: the intervals of the tapered strip, P2:L6074–6081

An interval of length `l` above a threshold is cut into a middle part, matched first, with two
margins of `⌈l^(1/16)⌉` sites; the two margins are then cut by the same rule. An interval at or
below the threshold is one short piece with half-width zero. Each piece, enlarged by its radius,
stays in the interval which produced it, so it misses all pieces produced before. The number of
pieces satisfies `N(l) = 1 + 2 N(⌈l^(1/16)⌉)`, whence `N(l) ≤ 2 √(log (2 + l)) - 1`, and each piece
has a bounded contribution to the exponential sum.
-/

public section

namespace SigmaModel

namespace GapTaperPieces

/-- One interval `[a, a + n)` of the strip, with half-width `U` and matching radius `r`
(`r = 0` for a short piece). -/
private structure Piece where
  a : ℕ
  n : ℕ
  U : ℕ
  r : ℕ

/-- The conditions on one piece which do not involve the other pieces. -/
private structure Fits (d C B : ℝ) (rmin h : ℕ) (p : Piece) : Prop where
  pos : 1 ≤ p.n
  width : (p.U:ℝ) ≤ C*Real.log (2+h)
  cost : (p.n:ℝ)*Real.exp (-d*p.U) ≤ B
  kind : (p.U = 0 ∧ (p.n:ℝ) ≤ C) ∨
    (rmin ≤ p.r ∧ 1 ≤ p.r ∧ (p.r:ℝ) ≤ (h:ℝ)^(1/16:ℝ) ∧ p.r ≤ p.a ∧ p.a+p.n+p.r ≤ h ∧
      p.n+4*p.r ≤ h ∧ (p.n:ℝ) ≤ C*(p.r:ℝ)^16 ∧ 2*p.U+1 ≤ p.n)

/-- The pieces of the interval `[s, s + l)`, in the order in which they are matched. -/
private structure Cut (d C B : ℝ) (rmin h s l : ℕ) (L : List Piece) : Prop where
  inside : ∀ p ∈ L, s+p.r ≤ p.a ∧ p.a+p.n+p.r ≤ s+l
  fits : ∀ p ∈ L, Fits d C B rmin h p
  sep : L.Pairwise fun p q => p.a+p.n+q.r ≤ q.a ∨ q.a+q.n+q.r ≤ p.a
  cover : ∀ y, s ≤ y → y < s+l → ∃ p ∈ L, p.a ≤ y ∧ y < p.a+p.n
  count : (L.length:ℝ) ≤ 2*Real.sqrt (Real.log (2+l))-1

private theorem one_le_log {l : ℕ} (hl : 1 ≤ l) : 1 ≤ Real.log (2+l) := by
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_three
  linarith

/-- The size of the margin and of the half-width for an interval above the threshold. -/
private theorem margin {d : ℝ} (hd : 0 < d) (rmin l : ℕ)
    (hl : (3*(rmin:ℝ)+36/d+7)^16 ≤ l) :
    let m := ⌈(l:ℝ)^(1/16:ℝ)⌉₊
    let U := ⌈Real.log (2+l)/d⌉₊
    3*rmin+6 ≤ m ∧ l ≤ m^16 ∧ 2*U+1+2*m ≤ l ∧ (m:ℝ) ≤ 2*(l:ℝ)^(1/16:ℝ) ∧
      Real.sqrt (Real.log (2+m)) ≤ Real.sqrt (Real.log (2+l))/3 := by
  intro m U
  set t : ℝ := (l:ℝ)^(1/16:ℝ) with ht
  have ht16 : t^16 = l := by
    have h1 : (1/16:ℝ) = ((16:ℕ):ℝ)⁻¹ := by norm_num
    rw [ht, h1]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg l) (by norm_num)
  have ht0 : 0 ≤ t := by positivity
  have hd36 : 0 < 36/d := by positivity
  have hr0 : (0:ℝ) ≤ rmin := Nat.cast_nonneg _
  have hT : 3*(rmin:ℝ)+36/d+7 ≤ t :=
    le_of_pow_le_pow_left₀ (n := 16) (by norm_num) ht0 (ht16 ▸ hl)
  have ht7 : 7 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hmt : t ≤ m := Nat.le_ceil t
  have hmt1 : (m:ℝ) ≤ t+1 := (Nat.ceil_lt_add_one ht0).le
  have hl1 : (1:ℝ) ≤ l := ht16 ▸ one_le_pow₀ ht1
  have hlog : Real.log (2+l) ≤ 2+16*t := by
    have h3 : Real.log (2+l) ≤ Real.log (3*l) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have h4 : Real.log 3 ≤ 3-1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h5 : Real.log l = 16*Real.log t := by
      rw [← ht16, Real.log_pow]; norm_num
    have h6 : Real.log t ≤ t-1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hlog0 : 0 ≤ Real.log (2+l) := Real.log_nonneg (by linarith)
  refine ⟨?_, ?_, ?_, by linarith, ?_⟩
  · have : 3*(rmin:ℝ)+6 ≤ m := by linarith
    exact_mod_cast this
  · have : (l:ℝ) ≤ (m:ℝ)^16 := ht16 ▸ pow_le_pow_left₀ ht0 hmt 16
    exact_mod_cast this
  · have hU : (U:ℝ) ≤ Real.log (2+l)/d+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hUd : Real.log (2+l)/d ≤ 18*t/d :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    have h36 : 36/d*t = 2*(18*t/d) := by ring
    have h15 : t ≤ t^15 := le_self_pow₀ ht1 (by norm_num)
    have hbig : (36/d+7)*t ≤ t^16 := by
      have : t^16 = t^15*t := pow_succ t 15
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) ht0
    have : 2*(U:ℝ)+1+2*m ≤ l := by
      rw [← ht16]
      nlinarith
    exact_mod_cast this
  · have h9 : (2+(m:ℝ))^9 ≤ l := by
      have h2 : 2+(m:ℝ) ≤ 2*t := by linarith
      have h7 : (512:ℝ) ≤ t^7 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht7 7)
      calc (2+(m:ℝ))^9 ≤ (2*t)^9 := pow_le_pow_left₀ (by positivity) h2 9
        _ = 512*t^9 := by ring
        _ ≤ t^7*t^9 := mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = l := by rw [← pow_add]; exact ht16
    have h10 : 9*Real.log (2+m) ≤ Real.log (2+l) := by
      have h := Real.log_le_log (by positivity) (h9.trans (by linarith : (l:ℝ) ≤ 2+l))
      rwa [Real.log_pow] at h
    have h11 : Real.log (2+m) ≤ (Real.sqrt (Real.log (2+l))/3)^2 := by
      rw [div_pow, Real.sq_sqrt hlog0]
      linarith
    exact (Real.sqrt_le_sqrt h11).trans (Real.sqrt_sq (by positivity)).le

/-- The recursive construction of P2:L6074–6081. -/
private theorem exists_cut {d C B : ℝ} {rmin h L0 : ℕ} (hd : 0 < d)
    (hL0 : (3*(rmin:ℝ)+36/d+7)^16 ≤ L0) (hC6 : (6:ℝ)^16 ≤ C) (hCL : (L0:ℝ) ≤ C)
    (hCd : 1/d+1 ≤ C) (hBL : (L0:ℝ) ≤ B) (hB1 : 1 ≤ B) (l : ℕ) (hl : 1 ≤ l) (s : ℕ)
    (hs : s+l ≤ h) : ∃ L, Cut d C B rmin h s l L := by
  induction l using Nat.strong_induction_on generalizing s with
  | _ l ih =>
    have hlh : l ≤ h := by omega
    have hlogl := one_le_log hl
    have hsqrt : 1 ≤ Real.sqrt (Real.log (2+l)) := Real.one_le_sqrt.mpr hlogl
    have hC0 : 0 ≤ C := le_trans (by positivity) hC6
    have hlogh := one_le_log (hl.trans hlh)
    by_cases hshort : l ≤ L0
    · have hlL : (l:ℝ) ≤ L0 := by exact_mod_cast hshort
      refine ⟨[⟨s, l, 0, 0⟩], ?_, ?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · simp
      · simp only [List.mem_singleton, forall_eq]
        refine ⟨hl, ?_, ?_, Or.inl ⟨rfl, hlL.trans hCL⟩⟩
        · simpa using mul_nonneg hC0 (zero_le_one.trans hlogh)
        · simpa using hlL.trans hBL
      · intro y hy hy'
        exact ⟨_, List.mem_singleton_self _, hy, hy'⟩
      · simp only [List.length_singleton, Nat.cast_one]
        linarith
    · have hbig : (3*(rmin:ℝ)+36/d+7)^16 ≤ l :=
        hL0.trans (by exact_mod_cast (not_le.mp hshort).le)
      obtain ⟨hm, hlm, hUm, hmt, hroot⟩ := margin hd rmin l hbig
      set m := ⌈(l:ℝ)^(1/16:ℝ)⌉₊ with hmdef
      set U := ⌈Real.log (2+l)/d⌉₊ with hUdef
      have hml : m < l := by omega
      obtain ⟨L₁, h₁⟩ := ih m hml (by omega) s (by omega)
      obtain ⟨L₂, h₂⟩ := ih m hml (by omega) (s+l-m) (by omega)
      let mid : Piece := ⟨s+m, l-2*m, U, m/3⟩
      have hfit : Fits d C B rmin h mid := by
        have hUlog : Real.log (2+l)/d ≤ U := Nat.le_ceil _
        have hUup : (U:ℝ) ≤ Real.log (2+l)/d+1 :=
          (Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hlogl) hd.le)).le
        refine ⟨by dsimp only [mid]; omega, ?_, ?_, Or.inr ?_⟩
        · have hmono : Real.log (2+l) ≤ Real.log (2+h) :=
            Real.log_le_log (by positivity) (by gcongr)
          calc (U:ℝ) ≤ Real.log (2+l)/d+1 := hUup
            _ ≤ Real.log (2+h)/d+Real.log (2+h) := by gcongr
            _ = (1/d+1)*Real.log (2+h) := by ring
            _ ≤ C*Real.log (2+h) :=
              mul_le_mul_of_nonneg_right hCd (zero_le_one.trans hlogh)
        · have hexp : Real.exp (-d*U) ≤ (2+l:ℝ)⁻¹ := by
            have h1 : Real.log (2+l) ≤ d*U := by
              rw [div_le_iff₀ hd] at hUlog
              linarith
            calc Real.exp (-d*U) ≤ Real.exp (-Real.log (2+l)) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = (2+l:ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          have hn : ((l-2*m:ℕ):ℝ) ≤ 2+l := by
            have : ((l-2*m:ℕ):ℝ) ≤ l := by exact_mod_cast Nat.sub_le l (2*m)
            linarith
          refine le_trans ?_ hB1
          calc ((l-2*m:ℕ):ℝ)*Real.exp (-d*U) ≤ (2+l)*(2+l:ℝ)⁻¹ :=
                mul_le_mul hn hexp (Real.exp_nonneg _) (by positivity)
            _ = 1 := mul_inv_cancel₀ (by positivity)
        · dsimp only [mid]
          refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, ?_, by omega⟩
          · have h1 : ((m/3:ℕ):ℝ) ≤ (m:ℝ)/3 := Nat.cast_div_le
            have h2 : (l:ℝ)^(1/16:ℝ) ≤ (h:ℝ)^(1/16:ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlh) (by norm_num)
            have h3 : 0 ≤ (l:ℝ)^(1/16:ℝ) := by positivity
            linarith
          · have h6 : l-2*m ≤ (6*(m/3))^16 :=
              (Nat.sub_le _ _).trans (hlm.trans (Nat.pow_le_pow_left (by omega) 16))
            have h7 : ((l-2*m:ℕ):ℝ) ≤ (6:ℝ)^16*((m/3:ℕ):ℝ)^16 := by
              rw [← mul_pow]
              exact_mod_cast h6
            exact h7.trans (mul_le_mul_of_nonneg_right hC6 (by positivity))
      have hmid : s+mid.r ≤ mid.a ∧ mid.a+mid.n+mid.r ≤ s+l := by
        dsimp only [mid]
        omega
      refine ⟨mid :: (L₁ ++ L₂), ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hmid
        rcases List.mem_append.mp hp with hp | hp
        · have := h₁.inside p hp
          omega
        · have := h₂.inside p hp
          omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hfit
        rcases List.mem_append.mp hp with hp | hp
        · exact h₁.fits p hp
        · exact h₂.fits p hp
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨h₁.sep, h₂.sep, ?_⟩⟩
        · intro q hq
          dsimp only [mid]
          rcases List.mem_append.mp hq with hq | hq
          · have := h₁.inside q hq
            omega
          · have := h₂.inside q hq
            omega
        · intro p hp q hq
          have := h₁.inside p hp
          have := h₂.inside q hq
          omega
      · intro y hy hy'
        by_cases hleft : y < s+m
        · obtain ⟨p, hp, hpy⟩ := h₁.cover y hy hleft
          exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), hpy⟩
        by_cases hright : s+l-m ≤ y
        · obtain ⟨p, hp, hpy⟩ := h₂.cover y hright (by omega)
          exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_right _ hp), hpy⟩
        refine ⟨mid, List.mem_cons_self, ?_⟩
        dsimp only [mid]
        omega
      · have c₁ := h₁.count
        have c₂ := h₂.count
        simp only [List.length_cons, List.length_append, Nat.cast_add, Nat.cast_one]
        linarith

end GapTaperPieces

open GapTaperPieces in
theorem GapTaperPieces.proof : GapTaperPieces.Stmt := by
  intro d hd rmin
  set L0 : ℕ := ⌈(3*(rmin:ℝ)+36/d+7)^16⌉₊ with hL0def
  set C : ℝ := (6:ℝ)^16+2*((L0:ℝ)+1)+1/d+2 with hCdef
  have h6 : (0:ℝ) ≤ (6:ℝ)^16 := by positivity
  have hL : (0:ℝ) ≤ L0 := Nat.cast_nonneg _
  have hd1 : 0 ≤ 1/d := by positivity
  have hC : 0 < C := by linarith
  refine ⟨C, hC, fun h hh => ?_⟩
  obtain ⟨L, hcut⟩ := exists_cut (d := d) (C := C) (B := (L0:ℝ)+1) (rmin := rmin) (h := h)
    (L0 := L0) hd (Nat.le_ceil _) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) h hh 0 (by omega)
  have hsqrt : 0 ≤ Real.sqrt (Real.log (2+h)) := Real.sqrt_nonneg _
  have hlen : (L.length:ℝ) ≤ 2*Real.sqrt (Real.log (2+h)) := by
    linarith [hcut.count]
  let p : ℕ → Piece := fun i => L.getD i ⟨0, 0, 0, 0⟩
  have hp : ∀ i (hi : i < L.length), p i = getElem L i hi := fun i hi =>
    List.getD_eq_getElem _ _ hi
  have hmem : ∀ i < L.length, p i ∈ L := fun i hi => by
    rw [hp i hi]
    exact List.getElem_mem hi
  have hsep : ∀ i j, i < j → j < L.length →
      (p i).a+(p i).n+(p j).r ≤ (p j).a ∨ (p j).a+(p j).n+(p j).r ≤ (p i).a := by
    intro i j hij hj
    rw [hp i (hij.trans hj), hp j hj]
    exact List.pairwise_iff_getElem.mp hcut.sep i j (hij.trans hj) hj hij
  refine ⟨L.length, fun i => (p i).a, fun i => (p i).n, fun i => (p i).U, fun i => (p i).r,
    ?_, ?_, ?_, ?_⟩
  · exact hlen.trans (mul_le_mul_of_nonneg_right (by linarith) hsqrt)
  · intro i hi
    have hf := hcut.fits _ (hmem i hi)
    have hin := hcut.inside _ (hmem i hi)
    refine ⟨hf.pos, show (p i).a+(p i).n ≤ h by omega, hf.width, ?_⟩
    rcases hf.kind with hk | ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    · exact Or.inl hk
    · exact Or.inr ⟨k1, k2, k3, k4, k5, k6, k7, k8, fun i' hi' => hsep i' i hi' hi⟩
  · intro y hy
    obtain ⟨q, hq, hqy⟩ := hcut.cover y (Nat.zero_le _) (by omega)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [← hp i hi] at hqy
    refine ⟨i, ⟨hi, hqy⟩, fun j ⟨hj, hjy⟩ => ?_⟩
    dsimp only at hjy
    rcases lt_trichotomy j i with hji | hji | hij
    · have := hsep j i hji hi
      omega
    · exact hji
    · have := hsep i j hij hj
      omega
  · calc ∑ i ∈ Finset.range L.length, ((p i).n:ℝ)*Real.exp (-d*(p i).U)
        ≤ ∑ _i ∈ Finset.range L.length, ((L0:ℝ)+1) :=
          Finset.sum_le_sum fun i hi => (hcut.fits _ (hmem i (Finset.mem_range.mp hi))).cost
      _ = (L.length:ℝ)*((L0:ℝ)+1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2*Real.sqrt (Real.log (2+h)))*((L0:ℝ)+1) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = (2*((L0:ℝ)+1))*Real.sqrt (Real.log (2+h)) := by ring
      _ ≤ C*Real.sqrt (Real.log (2+h)) :=
          mul_le_mul_of_nonneg_right (by linarith) hsqrt

end SigmaModel

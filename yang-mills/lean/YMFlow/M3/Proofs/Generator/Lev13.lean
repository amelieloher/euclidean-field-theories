module

public import YMFlow.M3.Proofs.Generator.Lev12

/-!
# l.generator, helper: the problem at `t = 0` on the coarse lattice is solvable
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {N : ℕ} {T T' : Type} {ι : Type} {ℓ : ι → ℝ} {cc : ℕ} {eh : ℝ} {G c : ι → Fam N Dir Dir} {n h : ι → Fam N Unit Dir}
  {K0 : Link ℤ → Link ℤ → LieEnd N}

/-- The values near the origin. -/
theorem near_zero (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {e : ℝ} {f : ι → Fam N T T'} (hf : SymF ℓ e cc f) {c' : ℕ} (hc : cc ≤ c') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i τ τ' α β x, ‖x‖ ≤ 2 → |f i τ τ' α β x| ≤ K * Lg (ℓ i) 0 ^ c' := by
  obtain ⟨K, hK, hb⟩ := (hf.mono (fun p : ι × T × T' × LieIdx N × LieIdx N => hℓ p.1) le_rfl hc).abs_le
  have hlog : 0 ≤ Real.log (1 + 2) := Real.log_nonneg (by norm_num)
  refine ⟨K * ((1 + 2) ^ |e| * (1 + Real.log (1 + 2)) ^ c'), by positivity, fun i τ τ' α β x hx => ?_⟩
  refine (hb (i, τ, τ', α, β) x).trans ?_
  have h1 := wt_near (p := e) (c := c') (U := 2) (hℓ i) (by norm_num) (x := 0) (y := x) (by rwa [zero_sub, norm_neg])
  rw [norm_zero, add_zero, Real.one_rpow, one_mul] at h1
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hK

/-- The linear correction. -/
def Bc (c : Fam N Dir Dir) (m : Fam N Unit Dir) (l : Dir) (α β : LieIdx N) : (Dir → ℝ) →L[ℝ] ℝ :=
  ∑ k, (1 / 4 * Th c m (0, k) (0, l) α β) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) k

theorem Bc_single (c : Fam N Dir Dir) (m : Fam N Unit Dir) (k l : Dir) (α β : LieIdx N) :
    Bc c m l α β (Pi.single k 1) = 1 / 4 * Th c m (0, k) (0, l) α β := by
  unfold Bc
  rw [sum_apply, Finset.sum_eq_single k]
  · show 1 / 4 * Th c m (0, k) (0, l) α β * (Pi.single k 1 : Dir → ℝ) k = _
    rw [Pi.single_eq_same, mul_one]
  · intro j _ hj
    show 1 / 4 * Th c m (0, j) (0, l) α β * (Pi.single k 1 : Dir → ℝ) j = _
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The solution. -/
def ms (c : Fam N Dir Dir) (m : Fam N Unit Dir) : Fam N Unit Dir := fun τ l α β x => 1 / 2 * m τ l α β x - Bc c m l α β x

theorem disp_near (k l : Dir) : ‖lkP.pos (Link.tgt ((0 : Pt ℤ), k)) - lkL.pos ((0 : Pt ℤ), l)‖ ≤ 2 ∧
    ‖lkP.pos (0 : Pt ℤ) - lkL.pos ((0 : Pt ℤ), l)‖ ≤ 2 ∧ ‖lkL.pos ((0 : Pt ℤ), k) - lkL.pos ((0 : Pt ℤ), l)‖ ≤ 2 := by
  have e0 : ptR (0 : Pt ℤ) = 0 := by funext i; simp [ptR]
  have e1 : ∀ l : Dir, lkL.pos ((0 : Pt ℤ), l) = hf l := fun l => by
    show ptR (0 : Pt ℤ) + hf l = _
    rw [e0, zero_add]
  have e2 : lkP.pos (Link.tgt ((0 : Pt ℤ), k)) = Pi.single k 1 := by
    rw [pos_P, Link.tgt, zero_add, ptR_unit]
  rw [e1, e1, e2, pos_P, e0]
  refine ⟨(norm_sub_le _ _).trans ?_, (norm_sub_le _ _).trans ?_, (norm_sub_le _ _).trans ?_⟩
  · rw [norm_unit, norm_hf]; norm_num
  · rw [norm_zero, norm_hf]; norm_num
  · rw [norm_hf, norm_hf]; norm_num

/-- The remainder is bounded by powers of the logarithm of the radius. -/
theorem th_bd (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {e e' : ℝ} {m : ι → Fam N Unit Dir} {c' : ℕ} (hm : SymF ℓ e c' m)
    (hc : SymF ℓ e' cc c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i k l α β,
      |Th (c i) (m i) (0, k) (0, l) α β| ≤ K * Lg (ℓ i) 0 ^ (cc + c') := by
  obtain ⟨K, hK, hb⟩ := near_zero hℓ hm (Nat.le_add_left c' cc)
  obtain ⟨K', hK', hb'⟩ := near_zero hℓ hc (Nat.le_add_right cc c')
  refine ⟨4 * K + 2 * K', by positivity, fun i k l α β => ?_⟩
  have h1 : ∀ k l α β, |Lib.Resolvent.pp (DD0 N) (kk lkP lkL (m i)) (0, k) (0, l) α β| ≤ 2 * (K * Lg (ℓ i) 0 ^ (cc + c')) :=
    fun k l α β => by
      rw [DD0_mul, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb i _ _ _ _ _ (disp_near k l).1) (hb i _ _ _ _ _ (disp_near k l).2.1))
  have h2 : |kk lkL lkL (c i) (0, k) (0, l) α β| ≤ K' * Lg (ℓ i) 0 ^ (cc + c') := hb' i _ _ _ _ _ (disp_near k l).2.2
  show |(Lib.Resolvent.pp (DD0 N) (kk lkP lkL (m i)) (0, k) (0, l) α β + Lib.Resolvent.pp (DD0 N) (kk lkP lkL (m i)) (0, l) (0, k) β α) -
    (kk lkL lkL (c i) (0, k) (0, l) α β + kk lkL lkL (c i) (0, k) (0, l) α β)| ≤ _
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (h1 k l α β) (h1 l k β α)))
    ((abs_add_le _ _).trans (add_le_add h2 h2))).trans (le_of_eq (by ring)))

/-- The class of the solution. -/
theorem ms_sym (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {m : ι → Fam N Unit Dir} {c' : ℕ} {e' : ℝ} (hm : SymF ℓ (eh + 2) c' m)
    (hc : SymF ℓ e' cc c) (hz : eh = -1 ∨ ∀ i, Th (c i) (m i) = 0) :
    SymF ℓ (eh + 2) (cc + c') fun i => ms (c i) (m i) := by
  have h1 : SymF ℓ (eh + 2) (cc + c') fun i τ l α β x => 1 / 2 * m i τ l α β x :=
    (hm.mono (fun p : ι × Unit × Dir × LieIdx N × LieIdx N => hℓ p.1) le_rfl (Nat.le_add_left c' cc)).smul (a := fun _ => 1 / 2) (A := 1 / 2) fun _ => by
      rw [abs_of_pos (by norm_num)]
  refine h1.sub ?_
  rcases hz with rfl | hz
  · obtain ⟨K, hK, hb⟩ := th_bd hℓ hm hc
    have h2 : ∀ k : Dir, Sym (fun p : ι × Unit × Dir × LieIdx N × LieIdx N => ℓ p.1) (-1 + 2) (cc + c')
        fun p x => 1 / 4 * Th (c p.1) (m p.1) (0, k) (0, p.2.2.1) p.2.2.2.1 p.2.2.2.2 * x k := fun k => by
      have h3 := (Sym.lin (fun p : ι × Unit × Dir × LieIdx N × LieIdx N => ℓ p.1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dir => ℝ) k)).smulLg (fun p : ι × Unit × Dir × LieIdx N × LieIdx N => hℓ p.1)
        (a := fun p : ι × Unit × Dir × LieIdx N × LieIdx N => 1 / 4 * Th (c p.1) (m p.1) (0, k) (0, p.2.2.1) p.2.2.2.1 p.2.2.2.2) (A := 1 / 4 * K)
        (c' := cc + c') (by positivity) fun p => by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), mul_assoc]
          exact mul_le_mul_of_nonneg_left (hb _ _ _ _ _) (by norm_num)
      rw [zero_add] at h3
      rw [show (-1 : ℝ) + 2 = 1 by norm_num]
      exact h3
    have h4 := Sym.sum Finset.univ fun k _ => h2 k
    convert h4 using 3 with p x
    show Bc _ _ _ _ _ x = _
    unfold Bc
    rw [sum_apply]; rfl
  · convert (Sym.zero : Sym (fun p : ι × Unit × Dir × LieIdx N × LieIdx N => ℓ p.1) (eh + 2) (cc + c') fun _ _ => 0)
      using 3 with p x
    show Bc _ _ _ _ _ x = _
    unfold Bc
    rw [sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hz]
    show (1 / 4 * (0 : ℝ)) * x k = 0
    ring

/-- The two equations for the solution. -/
theorem ms_eq {ℓ : ℝ} {c' : ℕ} {G c : Fam N Dir Dir} {n h m : Fam N Unit Dir}
    {A : ℕ → Dir → LieIdx N → LieIdx N → ℝ} {B : ℕ → Dir → LieIdx N → LieIdx N → (Dir → ℝ) →L[ℝ] ℝ} {K : ℝ}
    (hk : KK K0) (d : Dat K0 ℓ cc eh G c n h) (hm : Lm ℓ c' eh G c n h m A B K) (he1 : eh ≤ -1)
    (hT : ∀ e e' : Link ℤ, Th c m e e' = Th c m (0, e.2) (0, e'.2)) :
    Lib.Resolvent.pp (kk lkP lkL (ms c m)) K0 = kk lkP lkL h ∧
      Lib.Resolvent.pp (DD0 N) (kk lkP lkL (ms c m)) + aj (Lib.Resolvent.pp (DD0 N) (kk lkP lkL (ms c m))) = kk lkL lkL c := by
  have e0 : ∀ x e, kk lkP lkL (ms c m) x e = (1 / 2 : ℝ) • kk lkP lkL m x e - kk lkP lkL (aff 0 (Bc c m)) x e :=
    fun x e => by
      funext α β
      show 1 / 2 * m () e.2 α β _ - Bc c m e.2 α β _ = 1 / 2 * m () e.2 α β _ - (0 + Bc c m e.2 α β _)
      rw [zero_add]
  constructor
  · funext x e
    obtain ⟨C, hC, hw⟩ := sym_wt d.l (by linarith : eh + 2 ≤ 1) c'
    have hb : ∀ e' α γ, |kk lkP lkL m x e' α γ| ≤
        K * (C * (1 + ‖lkP.pos x - midpt e‖) ^ 2) * (1 + ‖midpt e - midpt e'‖) ^ 2 := fun e' α γ => by
      refine le_of_tendsto (hm.lim x e' α γ).abs (Eventually.of_forall fun L => (hm.bd x e' α γ L).trans ?_)
      have h1 := hw (lkP.pos x - midpt e) (midpt e - midpt e')
      rw [sub_add_sub_cancel] at h1
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hm.K0
    have h1 := ((sum_K hk.ok hb).1.hasSum.const_smul (1 / 2 : ℝ)).sub (aff_K hk.ok (e := e) 0 (Bc c m) x)
    have h2 : Lib.Resolvent.pp (kk lkP lkL m) K0 x e = kk lkP lkL h x e + kk lkP lkL h x e := congrFun (congrFun (eq_K hk d hm he1) x) e
    rw [show ∑' e', kk lkP lkL m x e' * K0 e' e = Lib.Resolvent.pp (kk lkP lkL m) K0 x e from rfl, h2, sub_zero, ← two_smul ℝ, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h1
    refine (h1.congr_fun fun e' => ?_).tsum_eq
    rw [e0, sub_mul, smul_mul_assoc]
  · have e1 : ∀ e e' α β, Lib.Resolvent.pp (DD0 N) (kk lkP lkL (ms c m)) e e' α β =
        1 / 2 * Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) e e' α β - 1 / 4 * Th c m e e' α β := fun e e' α β => by
      rw [hT e e', ← Bc_single, ← D_aff 0 (Bc c m) e e' α β, DD0_mul, DD0_mul, DD0_mul, e0, e0]
      show (1 / 2 * kk lkP lkL m e.tgt e' α β - kk lkP lkL (aff 0 (Bc c m)) e.tgt e' α β) -
        (1 / 2 * kk lkP lkL m e.1 e' α β - kk lkP lkL (aff 0 (Bc c m)) e.1 e' α β) =
        1 / 2 * (kk lkP lkL m e.tgt e' α β - kk lkP lkL m e.1 e' α β) -
          (kk lkP lkL (aff 0 (Bc c m)) e.tgt e' α β - kk lkP lkL (aff 0 (Bc c m)) e.1 e' α β)
      ring
    funext e e' α β
    have s1 : Th c m e' e β α = Th c m e e' α β := congrFun (congrFun (congrFun (congrFun (th_sym (m := m) d.cs) e) e') α) β
    have s2 : Th c m e e' α β = (Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) e e' α β + Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) e' e β α) -
      (kk lkL lkL c e e' α β + kk lkL lkL c e e' α β) := rfl
    show Lib.Resolvent.pp (DD0 N) (kk lkP lkL (ms c m)) e e' α β + Lib.Resolvent.pp (DD0 N) (kk lkP lkL (ms c m)) e' e β α = _
    rw [e1, e1, s1]
    linear_combination -(1 / 2 : ℝ) * s2

/-- **The problem at `t = 0`**: for symbols `c`, `h` of the orders `s+1`, `s` (`s = -5, -3, -1`) with the compatibility
relations there is a symbol `m` of the order `s+2` with `𝒟m + m*𝒟* = c`, `m𝒦 = h`. -/
theorem level0 (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (hk : KK K0) (sG : SymF ℓ (-2) cc G) (sn : SymF ℓ (-3) cc n)
    (sc : SymF ℓ (eh + 1) cc c) (sh : SymF ℓ eh cc h) (he : eh = -5 ∨ eh = -3 ∨ eh = -1)
    (gk : ∀ i, Lib.Resolvent.pp (DD0 N) (kk lkP lkL (n i)) + Lib.Resolvent.pp (kk lkL lkL (G i)) K0 = id0 N (Link ℤ))
    (nd : ∀ i, Lib.Resolvent.pp (kk lkP lkL (n i)) (DD0 N) = id0 N (Pt ℤ))
    (ck : ∀ i, Lib.Resolvent.pp (kk lkL lkL (c i)) K0 = Lib.Resolvent.pp (DD0 N) (kk lkP lkL (h i)))
    (hd : ∀ i, Lib.Resolvent.pp (kk lkP lkL (h i)) (DD0 N) = 0) (gs : ∀ i, aj (kk lkL lkL (G i)) = kk lkL lkL (G i))
    (cs : ∀ i, aj (kk lkL lkL (c i)) = kk lkL lkL (c i)) : ∃ (m : ι → Fam N Unit Dir) (c' : ℕ), SymF ℓ (eh + 2) c' m ∧
      ∀ i, Lib.Resolvent.pp (kk lkP lkL (m i)) K0 = kk lkP lkL (h i) ∧
        Lib.Resolvent.pp (DD0 N) (kk lkP lkL (m i)) + aj (Lib.Resolvent.pp (DD0 N) (kk lkP lkL (m i))) = kk lkL lkL (c i) := by
  have he1 : eh ≤ -1 := by rcases he with rfl | rfl | rfl <;> norm_num
  have he5 : -5 ≤ eh := by rcases he with rfl | rfl | rfl <;> norm_num
  obtain ⟨m, hm, A, B, hAB, hl, K, hK, hb⟩ := lim_m hℓ sG sn sc sh hd
    (by rcases he with h | h | h <;> [left; right; right] <;> linarith)
    (by rcases he with h | h | h <;> [left; left; right] <;> linarith)
  have d : ∀ i, Dat K0 (ℓ i) cc eh (G i) (c i) (n i) (h i) := fun i =>
    ⟨hℓ i, sG.comp fun p : Dir × Dir × LieIdx N × LieIdx N => (i, p), sn.comp fun p : Unit × Dir × LieIdx N × LieIdx N => (i, p),
      sc.comp fun p : Dir × Dir × LieIdx N × LieIdx N => (i, p), sh.comp fun p : Unit × Dir × LieIdx N × LieIdx N => (i, p),
      gk i, nd i, ck i, hd i, gs i, cs i⟩
  have hL : ∀ i, Lm (ℓ i) (cc + 1 + cc + 1) eh (G i) (c i) (n i) (h i) (m i) (A i) (B i) K := fun i =>
    ⟨hK, hl i, hb i⟩
  have hz : eh < -2 → ∀ i, Th (c i) (m i) = 0 := fun h i =>
    th_zero hk (d i) (hL i) he5 h (by rw [(hAB h).2]; rfl)
  have hT : ∀ i (e e' : Link ℤ), Th (c i) (m i) e e' = Th (c i) (m i) (0, e.2) (0, e'.2) := fun i e e' => by
    rcases he with h | h | h
    · rw [hz (by linarith) i]; rfl
    · rw [hz (by linarith) i]; rfl
    · exact th_const hk (d i) (hL i) he1 (by linarith) (by linarith) e e'
  refine ⟨fun i => ms (c i) (m i), _, ms_sym hℓ hm sc ?_, fun i => ms_eq hk (d i) (hL i) he1 (hT i)⟩
  rcases he with h | h | h
  · exact Or.inr (hz (by linarith))
  · exact Or.inr (hz (by linarith))
  · exact Or.inl h

end YMFlow.M3.Proofs.Generator

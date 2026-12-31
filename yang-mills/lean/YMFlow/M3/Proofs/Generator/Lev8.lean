module

public import YMFlow.M3.Proofs.Generator.Lev7

/-!
# l.generator, helper: the truncated solution satisfies the equations at `t = 0` up to errors which tend to zero
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' T T' : Type}

/-- A bounded row against an absolutely summable column. -/
theorem sum_bd {f : S → S' → LieEnd N} {g : S' → S'' → LieEnd N} {s : S} {s'' : S''} {B : ℝ}
    (hf : ∀ s' α γ, |f s s' α γ| ≤ B) (hg : ∀ γ β, Summable fun s' => |g s' s'' γ β|) :
    Summable fun s' => f s s' * g s' s'' := by
  refine Pi.summable.2 fun α => Pi.summable.2 fun β => ?_
  refine Summable.of_norm_bounded (summable_sum fun γ (_ : γ ∈ Finset.univ) => (hg γ β).mul_left B) fun s' => ?_
  show ‖(f s s' * g s' s'') α β‖ ≤ _
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hf s' α γ) (abs_nonneg _)

/-- The product of a kernel with a translated kernel. -/
theorem pp_shift {r t t' : ℝ} {F : ℕ → S → S' → LieEnd N} {g g' : ℕ → S' → S'' → LieEnd N} (σ : S'' → S'') (hF : Sz r F)
    (hg : L1c t g) (hg' : L1c t' g') (e : ∀ L s s'', g L s (σ s'') - g L s s'' = g' L s s'') :
    Sz (r + t') fun L s s'' => Lib.Resolvent.pp (F L) (g L) s (σ s'') - Lib.Resolvent.pp (F L) (g L) s s'' := by
  have h1 := hF.mul_c hg'
  convert h1 using 1
  funext L s s''
  obtain ⟨K, hK, hb⟩ := hF
  obtain ⟨K', hK', hb'⟩ := hg
  have s1 := fun s'' => sum_bd (f := F L) (g := g L) (s := s) (s'' := s'') (fun s' α γ => hb L s s' α γ)
    fun γ β => (hb' L s'' γ β).1
  unfold Lib.Resolvent.pp
  rw [← (s1 _).tsum_sub (s1 _)]
  refine tsum_congr fun s' => ?_
  rw [← mul_sub, e]

section Errors

variable {K0 : Link ℤ → Link ℤ → LieEnd N} {ℓ : ℝ} {cc : ℕ} {eh : ℝ} {G c : Fam N Dir Dir} {n h : Fam N Unit Dir}

/-- The truncated solution (twice). -/
def mT (G c : Fam N Dir Dir) (n h : Fam N Unit Dir) (L : ℕ) : Pt ℤ → Link ℤ → LieEnd N :=
  Lib.Resolvent.pp (tP n L) (tL c L) + Lib.Resolvent.pp (tP h L) (tL G L)

/-- The error in `𝒟m + m*𝒟*` (one half of it). -/
def Er (K0 : Link ℤ → Link ℤ → LieEnd N) (G c : Fam N Dir Dir) (n h : Fam N Unit Dir) (L : ℕ) :
    Link ℤ → Link ℤ → LieEnd N :=
  Lib.Resolvent.pp (Lib.Resolvent.pp (DD0 N) (tP n L) + Lib.Resolvent.pp (tL G L) K0 - id0 N (Link ℤ)) (tL c L) -
    Lib.Resolvent.pp (Lib.Resolvent.pp (tL c L) K0 - Lib.Resolvent.pp (DD0 N) (tP h L)) (tL G L)

/-- A kernel of the truncation is at last the kernel. -/
theorem tf_ev (a : Lbl S T) (a' : Lbl S' T') (f : Fam N T T') (s : S) (s' : S') :
    ∀ᶠ L in atTop, kk a a' (tf f L) s s' = kk a a' f s s' := by
  have h1 : Tendsto (fun L : ℕ => ((2 : ℝ) ^ L)) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [h1.eventually_ge_atTop ‖a.pos s - a'.pos s'‖] with L hL
  funext α β
  show ct L _ * f _ _ α β _ = f _ _ α β _
  rw [ct_one hL, one_mul]

theorem tL_sym {f : Fam N Dir Dir} (hf : aj (kk lkL lkL f) = kk lkL lkL f) (L : ℕ) : aj (tL f L) = tL f L := by
  funext e e' α β
  have := congrFun (congrFun (congrFun (congrFun hf e) e') α) β
  show ct L (lkL.pos e' - lkL.pos e) * kk lkL lkL f e' e β α = ct L (lkL.pos e - lkL.pos e') * kk lkL lkL f e e' α β
  rw [← this, ← ct_neg, neg_sub]; rfl

variable (hk : KK K0) (d : Dat K0 ℓ cc eh G c n h) (he5 : -5 ≤ eh) (he1 : eh ≤ -1)
include d

theorem Dat.mK (hk : KK K0) (L : ℕ) : Lib.Resolvent.pp (mT G c n h L) K0 = tP h L + tP h L +
    ((Lib.Resolvent.pp (Lib.Resolvent.pp (tP n L) (DD0 N) - id0 N (Pt ℤ)) (tP h L) + Lib.Resolvent.pp (tP n L) (Lib.Resolvent.pp (tL c L) K0 - Lib.Resolvent.pp (DD0 N) (tP h L))) +
      (Lib.Resolvent.pp (tP h L) (Lib.Resolvent.pp (DD0 N) (tP n L) + Lib.Resolvent.pp (tL G L) K0 - id0 N (Link ℤ)) - Lib.Resolvent.pp (Lib.Resolvent.pp (tP h L) (DD0 N)) (tP n L))) :=
  ident1 lo_DD0 hk.lo (Dat.loL d.l d.sG L) (Dat.loL d.l d.sc L) (Dat.loP d.l d.sn L) (Dat.loP d.l d.sh L)

theorem Dat.Dm (hk : KK K0) (L : ℕ) : Lib.Resolvent.pp (DD0 N) (mT G c n h L) + aj (Lib.Resolvent.pp (DD0 N) (mT G c n h L)) =
    tL c L + tL c L + (Er K0 G c n h L + aj (Er K0 G c n h L)) :=
  ident2 lo_DD0 hk.lo (Dat.loL d.l d.sG L) (Dat.loL d.l d.sc L) (Dat.loP d.l d.sn L) (Dat.loP d.l d.sh L) hk.sym
    (tL_sym d.gs L) (tL_sym d.cs L)

include hk he1 he5

omit he5 in
/-- The error in `m𝒦 = h` tends to zero. -/
theorem Dat.mK_sz : ∃ r < 0, Sz r fun L => Lib.Resolvent.pp (mT G c n h L) K0 - (tP h L + tP h L) := by
  have hδ : (0 : ℝ) < 1 / 8 := by norm_num
  set p := max eh (-4) with hp
  have hp1 : eh ≤ p := le_max_left _ _
  have hp4 : -4 ≤ p := le_max_right _ _
  have hpm : p ≤ -1 := max_le he1 (by norm_num)
  have hsh : Fs ℓ p cc h := Sym.mono (fun _ => d.l) d.sh hp1 le_rfl
  have t1 := (d.szE' hδ).mul_c (l1c_tf lkP lkL d.l hsh hp4 hδ)
  have t2 := Sz.mul_r (l1r_tf lkP lkL d.l d.sn (by norm_num) hδ) (d.szF hk hδ he1)
  have t3 := Sz.mul_r (l1r_tf lkP lkL d.l hsh hp4 hδ) (d.szE hk hδ)
  have t4 := (d.szhD hδ he1).mul_c (l1c_tf lkP lkL d.l d.sn (by norm_num) hδ)
  refine ⟨p + 1 / 4, by linarith, ?_⟩
  have key := ((t1.mono (t := p + 1 / 4) (by linarith)).add (t2.mono (by linarith))).add
    ((t3.mono (t := p + 1 / 4) (by linarith)).sub (t4.mono (by linarith)))
  convert key using 2 with L
  rw [d.mK hk L, add_sub_cancel_left]; rfl

theorem Dat.Er_sz : Sz (eh + 5 / 4) (Er K0 G c n h) := by
  have hδ : (0 : ℝ) < 1 / 8 := by norm_num
  have t1 := (d.szE hk hδ).mul_c (l1c_tf lkL lkL d.l d.sc (by linarith) hδ)
  have t2 := (d.szF hk hδ he1).mul_c (l1c_tf lkL lkL d.l d.sG (by norm_num) hδ)
  exact (t1.mono (by linarith)).sub (t2.mono (by linarith))

omit he5 in
/-- The differences of the error in `𝒟m + m*𝒟*` tend to zero. -/
theorem Dat.Er_diff (he4 : -4 ≤ eh) {u : Pt ℤ} (hu : ‖ptR u‖ ≤ 1) :
    Sz (eh + 1 / 4) fun L e e' => Er K0 G c n h L e (lkL.sh u e') - Er K0 G c n h L e e' := by
  have hδ : (0 : ℝ) < 1 / 8 := by norm_num
  have t1 := pp_shift (lkL.sh u) (d.szE hk hδ) (l1c_tf lkL lkL d.l d.sc (by linarith) hδ)
    (l1c_dtf lkL lkL d.l d.sc (by linarith) hδ hu) fun L s s'' => kk_dtf lkL lkL c u L s s''
  have t2 := pp_shift (lkL.sh u) (d.szF hk hδ he1) (l1c_tf lkL lkL d.l d.sG (by norm_num) hδ)
    (l1c_dtf lkL lkL d.l d.sG (by norm_num) hδ hu) fun L s s'' => kk_dtf lkL lkL G u L s s''
  convert (t1.mono (t := eh + 1 / 4) (by linarith)).sub (t2.mono (by linarith)) using 1
  funext L e e'
  exact sub_sub_sub_comm _ _ _ _

omit d he5 he1 in
theorem Er_ti (L : ℕ) : TI lkL lkL (Er K0 G c n h L) := by
  have hD : TI lkL lkP (DD0 N) := fun u e x => by
    show (if (lkL.sh u e).tgt = lkP.sh u x then (1 : LieEnd N) else 0) - (if (lkL.sh u e).1 = lkP.sh u x then 1 else 0) =
      (if e.tgt = x then 1 else 0) - if e.1 = x then 1 else 0
    have e1 : lkP.sh u x = x + u := rfl
    have e2 : (lkL.sh u e).1 = e.1 + u := rfl
    have e3 : (lkL.sh u e).tgt = e.tgt + u := by
      show e.1 + u + unit e.2 = e.1 + unit e.2 + u
      abel
    simp only [e1, e2, e3, add_left_inj]
  have hI : TI lkL lkL (id0 N (Link ℤ)) := fun u e e' => by
    show (if lkL.shE u e = lkL.shE u e' then (1 : LieEnd N) else 0) = if e = e' then 1 else 0
    by_cases h : e = e'
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg fun h' => h ((lkL.shE u).injective h')]
  have hG : TI lkL lkL (tL G L) := ti_kk _ _ _
  have hc : TI lkL lkL (tL c L) := ti_kk _ _ _
  have hn : TI lkP lkL (tP n L) := ti_kk _ _ _
  have hh : TI lkP lkL (tP h L) := ti_kk _ _ _
  exact ((((hD.pp hn).add (hG.pp hk.ti)).sub hI).pp hc).sub (((hc.pp hk.ti).sub (hD.pp hh)).pp hG)

end Errors

end YMFlow.M3.Proofs.Generator

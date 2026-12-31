module

public import YMFlow.M3.Proofs.Ends.RetOne

/-!
# l.ends, helper: the retained second derivative at `ϑ = 1`

The clause `EnergyTwo` of x.retained, read for the effective vertex `W2r` of the splitting (`ret2`): at the columns of `Ξ_c` it is
`W_{∞,1}'' - (log 𝔥)'' + a_{∞,1}𝒦` of one lattice.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀}
  {W1 : LocalAction N c₁ Cj₁} {H : HaarChart N} {J : JointData N}

/-- The gapped ghosts. -/
abbrev nJ (K : Construction N ε) (X : Lie N) (J : JointData N) : GLab N → JLab N → T3 := tl (TKer.jrow (DcircPlus K X J.So) (0 : TKer N (Pt ℤ) (Link ℤ))).lab

theorem nJ_ne {φ : GLab N} {k : JLab N} (h : nJ K X J φ k ≠ 0) : ∃ q : FLab N, Lib.Graphs.jl q = k := by
  obtain ⟨e | e, α⟩ := k
  · exact ⟨(e, α), rfl⟩
  · exact absurd rfl h

/-- The two dressed slots. -/
abbrev x2 (K : Construction N ε) (X : Lie N) (J : JointData N) (a : Fin 2 → FLab N) (z : Fin 2 → JLab N) : T3 := ∏ r, xiT K X J (z r) (a r)

theorem x2_eq (a : Fin 2 → FLab N) (z : Fin 2 → JLab N) : x2 K X J a z = xiT K X J (z 0) (a 0) * xiT K X J (z 1) (a 1) := Fin.prod_univ_two _

theorem ho_W {a : Fin 2 → FLab N} (hs : ∀ n, Summable fun i => |Retained.twoW K W1 H X J a i n|) :
    ∃ s : T3, HasSum (fun z => x2 K X J a z * wV K X W1 H z) s ∧ ∀ n : Fin 3, ∑' i, Retained.twoW K W1 H X J a i n = s n := by
  obtain ⟨h1, h2⟩ := emb_sum (F := fun z => x2 K X J a z * wV K X W1 H z) id Function.injective_id (fun z _ => ⟨z, rfl⟩)
    (t := fun i n => Retained.twoW K W1 H X J a i n) (fun i n => by
      rw [x2_eq]
      exact T3.coefProd_three _ _ _ n) hs
  exact ⟨_, h1.summable.hasSum, h2⟩

theorem ho_G2 {a : Fin 2 → FLab N} (hs : ∀ n, Summable fun x => |Retained.twoGhost K X J a x n|) :
    ∃ s : T3, HasSum (fun z => x2 K X J a z * gg2 (jD2 K.b X) (nJ K X J) z) s ∧ ∀ n : Fin 3, ∑' x, Retained.twoGhost K X J a x n = s n := by
  obtain ⟨h1, h2⟩ := emb_sum
    (F := fun q : (Fin 2 → JLab N) × (GLab N × JLab N) => x2 K X J a q.1 * (nJ K X J q.2.1 q.2.2 * jD2 K.b X q.1 q.2.2 q.2.1))
    (fun x : (Fin 2 → JLab N) × GLab N × FLab N => (x.1, (x.2.1, Lib.Graphs.jl x.2.2))) (fun x y e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
      exact Prod.ext e1 (Prod.ext e2 (fl_inj' e3))) (fun q hq => by
      obtain ⟨k, hk⟩ := nJ_ne (left_ne_zero_of_mul (right_ne_zero_of_mul hq))
      exact ⟨(q.1, q.2.1, k), Prod.ext rfl (Prod.ext rfl hk)⟩)
    (t := fun x n => Retained.twoGhost K X J a x n) (fun x n => by
      unfold Retained.twoGhost
      rw [T3.coefProd_four, x2_eq]
      exact congrArg (fun y : T3 => y n) (mul_assoc _ _ _)) hs
  obtain ⟨h3, h4⟩ := pull_sum (f := x2 K X J a) (h := fun z (p : GLab N × JLab N) => nJ K X J p.1 p.2 * jD2 K.b X z p.2 p.1) h1
    (ghSm (YMFlow.Lib.Misc.K_b_pos K) (nJ K X J)).two fun _ _ => rfl
  exact ⟨_, sm_has h3 h4.symm, h2⟩

theorem ho_G1 {a : Fin 2 → FLab N} (hs : ∀ n, Summable fun x => |Retained.twoGhostSq K X J a x n|) :
    ∃ s : T3, HasSum (fun z => x2 K X J a z * gg1 (jD1 K.b X) (nJ K X J) z) s ∧ ∀ n : Fin 3, ∑' x, Retained.twoGhostSq K X J a x n = s n := by
  obtain ⟨h1, h2⟩ := emb_sum
    (F := fun q : (Fin 2 → JLab N) × (GLab N × JLab N × GLab N × JLab N) => x2 K X J a q.1 *
      (nJ K X J q.2.1 q.2.2.1 * jD1 K.b X (q.1 0) q.2.2.1 q.2.2.2.1 * (nJ K X J q.2.2.2.1 q.2.2.2.2 * jD1 K.b X (q.1 1) q.2.2.2.2 q.2.1)))
    (fun x : (Fin 2 → JLab N) × GLab N × FLab N × GLab N × FLab N => (x.1, (x.2.1, Lib.Graphs.jl x.2.2.1, x.2.2.2.1, Lib.Graphs.jl x.2.2.2.2))) (fun x y e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 e3
      obtain ⟨e4, e5⟩ := Prod.ext_iff.1 e4
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext (fl_inj' e3) (Prod.ext e4 (fl_inj' e5))))) (fun q hq => by
      obtain ⟨k, hk⟩ := nJ_ne (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hq)))
      obtain ⟨l, hl⟩ := nJ_ne (left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hq)))
      exact ⟨(q.1, q.2.1, k, q.2.2.2.1, l), Prod.ext rfl (Prod.ext rfl (Prod.ext hk (Prod.ext rfl hl)))⟩)
    (t := fun x n => Retained.twoGhostSq K X J a x n) (fun x n => by
      unfold Retained.twoGhostSq
      rw [T3.coefProd_eq_prod, Fin.prod_univ_six, x2_eq]
      have k : ∀ A B C D E F : T3, A * B * C * D * E * F = A * B * (C * D * (E * F)) := fun _ _ _ _ _ _ => by ring
      exact congrArg (fun y : T3 => y n) (k _ _ _ _ _ _)) hs
  obtain ⟨h3, h4⟩ := pull_sum (f := x2 K X J a) (h := fun z (p : GLab N × JLab N × GLab N × JLab N) =>
    nJ K X J p.1 p.2.1 * jD1 K.b X (z 0) p.2.1 p.2.2.1 * (nJ K X J p.2.2.1 p.2.2.2 * jD1 K.b X (z 1) p.2.2.2 p.1)) h1
    (ghSm (YMFlow.Lib.Misc.K_b_pos K) (nJ K X J)).one fun _ _ => rfl
  exact ⟨_, sm_has h3 h4.symm, h2⟩

section Lines

variable (vg : Vx X (jointLinkSites K.b) (gJ J))
include vg

theorem ho_Q {a : Fin 2 → FLab N} (hs : ∀ n, Summable fun x => |Retained.twoQuartic K W0 X J a x n|) :
    ∃ s : T3, HasSum (fun z => x2 K X J a z * U2 (phQ K X W0) (gJ J) z) s ∧ ∀ n : Fin 3, ∑' x, Retained.twoQuartic K W0 X J a x n = s n := by
  obtain ⟨h1, h2⟩ := emb_sum
    (F := fun q : (Fin 2 → JLab N) × (Fin 2 → JLab N) => x2 K X J a q.1 * (phQ K X W0 (Sum.elim q.1 q.2) * gJ J q.2))
    (fun x : (Fin 2 → JLab N) × FLab N × FLab N => (x.1, ![Lib.Graphs.jl x.2.1, Lib.Graphs.jl x.2.2])) (fun x y e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 (fl_two e2)) (fun q hq => by
      obtain ⟨p, hp⟩ := gJ_ne (right_ne_zero_of_mul (right_ne_zero_of_mul hq))
      exact ⟨(q.1, p), Prod.ext rfl hp⟩)
    (t := fun x n => Retained.twoQuartic K W0 X J a x n) (fun x n => by
      unfold Retained.twoQuartic
      rw [T3.coefProd_four, x2_eq]
      exact congrArg (fun y : T3 => y n) (mul_assoc _ _ _)) hs
  exact ⟨_, one_U2 (stJ K) (phQ_vx W0) vg h1, h2⟩

theorem ho_L {τ : ℝ} (hτ : CpTau K X τ) (sg : ∀ a b, gJ J ![a, b] = gJ J ![b, a]) {a : Fin 2 → FLab N} (hs : ∀ n, Summable fun x => |Retained.twoLoop K W0 X J a x n|) :
    ∃ s : T3, HasSum (fun z => x2 K X J a z * U4 (phV K X W0) (gJ J) z) s ∧ ∀ n : Fin 3, ∑' x, Retained.twoLoop K W0 X J a x n = s n := by
  have vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  have p1 : ∀ i j k : JLab N, phV K X W0 ![i, j, k] = phV K X W0 ![j, i, k] := fun i j k => by
    rw [← phV_perm W0 hτ (Equiv.swap 0 1) ![j, i, k]]
    exact congrArg _ (funext fun r => by fin_cases r <;> rfl)
  have p2 : ∀ i j k : JLab N, phV K X W0 ![i, j, k] = phV K X W0 ![i, k, j] := fun i j k => by
    rw [← phV_perm W0 hτ (Equiv.swap 1 2) ![i, k, j]]
    exact congrArg _ (funext fun r => by fin_cases r <;> rfl)
  obtain ⟨h1, h2⟩ := emb_sum
    (F := fun q : ((Fin 2 → JLab N) × (Fin 2 → JLab N)) × (Fin 2 → JLab N) => (x2 K X J a q.1.1 * gJ J q.1.2) *
      ((phV K X W0 ![q.2 0, q.1.1 0, q.1.2 0] * phV K X W0 ![q.2 1, q.1.1 1, q.1.2 1]) * gJ J q.2))
    (fun x : (Fin 2 → JLab N) × (Fin 4 → FLab N) => ((x.1, ![Lib.Graphs.jl (x.2 2), Lib.Graphs.jl (x.2 3)]), ![Lib.Graphs.jl (x.2 1), Lib.Graphs.jl (x.2 0)])) (fun x y e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e1
      have k1 := Prod.ext_iff.1 (fl_two (a₁ := (x.2 2, x.2 3)) (a₂ := (y.2 2, y.2 3)) e1)
      have k2 := Prod.ext_iff.1 (fl_two (a₁ := (x.2 1, x.2 0)) (a₂ := (y.2 1, y.2 0)) e2)
      refine Prod.ext e0 (funext fun r => ?_)
      fin_cases r
      exacts [k2.2, k2.1, k1.1, k1.2]) (fun q hq => by
      obtain ⟨p, hp⟩ := gJ_ne (right_ne_zero_of_mul (left_ne_zero_of_mul hq))
      obtain ⟨p', hp'⟩ := gJ_ne (right_ne_zero_of_mul (right_ne_zero_of_mul hq))
      exact ⟨(q.1.1, ![p'.2, p'.1, p.1, p.2]), Prod.ext (Prod.ext rfl hp) hp'⟩)
    (t := fun x n => Retained.twoLoop K W0 X J a x n) (fun x n => by
      unfold Retained.twoLoop
      rw [T3.coefProd_eq_prod, Fin.prod_univ_six, x2_eq]
      have k : ∀ A B C D E F : T3, A * B * C * D * E * F = A * B * E * (D * F * C) := fun _ _ _ _ _ _ => by ring
      refine congrArg (fun y : T3 => y n) ((k _ _ _ _ _ _).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)))
      · exact p1 _ _ _
      · exact (p2 _ _ _).trans (p1 _ _ _)
      · exact sg (Lib.Graphs.jl (x.2 0)) (Lib.Graphs.jl (x.2 1))) hs
  exact ⟨_, one_U4 (stJ K) vV vg h1, h2⟩

theorem ho_TW (hp : Vx X (jointLinkSites K.b) fun x : Fin 1 → JLab N => wV K X W1 H ![x 0]) {a : Fin 2 → FLab N}
    (hs : ∀ n, Summable fun x => |Retained.tadW K W0 W1 H X J a x n|) :
    ∃ s : T3, HasSum (fun z => x2 K X J a z * U6 (phV K X W0) (fun i => wV K X W1 H ![i]) (gJ J) z) s ∧ ∀ n : Fin 3, ∑' x, Retained.tadW K W0 W1 H X J a x n = s n := by
  obtain ⟨h1, h2⟩ := emb_sum
    (F := fun q : (Fin 2 → JLab N) × (Fin 2 → JLab N) => x2 K X J a q.1 * ((wV K X W1 H ![q.2 0] * phV K X W0 ![q.2 1, q.1 0, q.1 1]) * gJ J q.2))
    (fun x : FLab N × FLab N × (Fin 2 → JLab N) => (x.2.2, ![Lib.Graphs.jl x.1, Lib.Graphs.jl x.2.1])) (fun x y e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have k := Prod.ext_iff.1 (fl_two (a₁ := (x.1, x.2.1)) (a₂ := (y.1, y.2.1)) e2)
      exact Prod.ext k.1 (Prod.ext k.2 e1)) (fun q hq => by
      obtain ⟨p, hp⟩ := gJ_ne (right_ne_zero_of_mul (right_ne_zero_of_mul hq))
      exact ⟨(p.1, p.2, q.1), Prod.ext rfl hp⟩)
    (t := fun x n => Retained.tadW K W0 W1 H X J a x n) (fun x n => by
      unfold Retained.tadW
      rw [T3.coefProd_five, x2_eq]
      have k : ∀ A B C D E : T3, A * B * C * D * E = D * E * (A * C * B) := fun _ _ _ _ _ => by ring
      exact congrArg (fun y : T3 => y n) (k _ _ _ _ _)) hs
  exact ⟨_, one_U6 (p := fun i => wV K X W1 H ![i]) (stJ K) (phV_vx W0 2) vg hp h1, h2⟩

theorem ho_TL (sg : ∀ a b, gJ J ![a, b] = gJ J ![b, a]) {a : Fin 2 → FLab N} (hs : ∀ n, Summable fun x => |Retained.tadLoop K W0 X J a x n|) :
    ∃ s : T3, HasSum (fun z => x2 K X J a z * U6 (phV K X W0) (tad (phV K X W0) (gJ J)) (gJ J) z) s ∧ ∀ n : Fin 3, ∑' x, Retained.tadLoop K W0 X J a x n = s n := by
  have vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  obtain ⟨h1, h2⟩ := emb_sum
    (F := fun q : ((Fin 2 → JLab N) × (Fin 2 → JLab N)) × (Fin 2 → JLab N) => (x2 K X J a q.1.1 * (phV K X W0 ![q.1.2 1, q.1.1 0, q.1.1 1] * gJ J q.1.2)) *
      (phV K X W0 ![q.1.2 0, q.2 0, q.2 1] * gJ J q.2))
    (fun x : FLab N × FLab N × (Fin 2 → JLab N) × FLab N × FLab N => ((x.2.2.1, ![Lib.Graphs.jl x.1, Lib.Graphs.jl x.2.1]), ![Lib.Graphs.jl x.2.2.2.2, Lib.Graphs.jl x.2.2.2.1])) (fun x y e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e1
      have k := Prod.ext_iff.1 (fl_two (a₁ := (x.1, x.2.1)) (a₂ := (y.1, y.2.1)) e1)
      have k' := Prod.ext_iff.1 (fl_two (a₁ := (x.2.2.2.2, x.2.2.2.1)) (a₂ := (y.2.2.2.2, y.2.2.2.1)) e2)
      exact Prod.ext k.1 (Prod.ext k.2 (Prod.ext e0 (Prod.ext k'.2 k'.1)))) (fun q hq => by
      obtain ⟨p, hp⟩ := gJ_ne (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hq)))
      obtain ⟨p', hp'⟩ := gJ_ne (right_ne_zero_of_mul (right_ne_zero_of_mul hq))
      exact ⟨(p.1, p.2, q.1.1, p'.2, p'.1), Prod.ext (Prod.ext rfl hp) hp'⟩)
    (t := fun x n => Retained.tadLoop K W0 X J a x n) (fun x n => by
      unfold Retained.tadLoop
      rw [T3.coefProd_eq_prod, Fin.prod_univ_six, x2_eq]
      have k : ∀ A B C D E F : T3, A * B * C * D * E * F = E * F * (D * C) * (B * A) := fun _ _ _ _ _ _ => by ring
      exact congrArg (fun y : T3 => y n) ((k _ _ _ _ _ _).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (sg (Lib.Graphs.jl x.2.2.2.1) (Lib.Graphs.jl x.2.2.2.2)))))) hs
  obtain ⟨t1, t2⟩ := tad_fold (cp := jCellPt K.b) (stJ K) vV vg.tp
  exact ⟨_, one_U6' (h := fun i (y : Fin 2 → JLab N) => phV K X W0 ![i, y 0, y 1] * gJ J y) (stJ K) vV vg t1 t2 h1, h2⟩

theorem ho_TG (hp : Vx X (jointLinkSites K.b) fun x : Fin 1 → JLab N => gt (jD1 K.b X) (nJ K X J) (x 0)) {a : Fin 2 → FLab N}
    (hh : ∀ i, Sm fun p : GLab N × JLab N => nJ K X J p.1 p.2 * jD1 K.b X i p.2 p.1) (hs : ∀ n, Summable fun x => |Retained.tadGhost K W0 X J a x n|) :
    ∃ s : T3, HasSum (fun z => x2 K X J a z * U6 (phV K X W0) (gt (jD1 K.b X) (nJ K X J)) (gJ J) z) s ∧
      ∀ n : Fin 3, ∑' x, Retained.tadGhost K W0 X J a x n = s n := by
  obtain ⟨h1, h2⟩ := emb_sum
    (F := fun q : ((Fin 2 → JLab N) × (Fin 2 → JLab N)) × (GLab N × JLab N) => (x2 K X J a q.1.1 * (phV K X W0 ![q.1.2 1, q.1.1 0, q.1.1 1] * gJ J q.1.2)) *
      (nJ K X J q.2.1 q.2.2 * jD1 K.b X (q.1.2 0) q.2.2 q.2.1))
    (fun x : FLab N × FLab N × (Fin 2 → JLab N) × GLab N × FLab N => ((x.2.2.1, ![Lib.Graphs.jl x.1, Lib.Graphs.jl x.2.1]), (x.2.2.2.1, Lib.Graphs.jl x.2.2.2.2))) (fun x y e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e1
      obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
      have k := Prod.ext_iff.1 (fl_two (a₁ := (x.1, x.2.1)) (a₂ := (y.1, y.2.1)) e1)
      exact Prod.ext k.1 (Prod.ext k.2 (Prod.ext e0 (Prod.ext e2 (fl_inj' e3))))) (fun q hq => by
      obtain ⟨p, hp⟩ := gJ_ne (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hq)))
      obtain ⟨k, hk⟩ := nJ_ne (left_ne_zero_of_mul (right_ne_zero_of_mul hq))
      exact ⟨(p.1, p.2, q.1.1, q.2.1, k), Prod.ext (Prod.ext rfl hp) (Prod.ext rfl hk)⟩)
    (t := fun x n => Retained.tadGhost K W0 X J a x n) (fun x n => by
      unfold Retained.tadGhost
      rw [T3.coefProd_eq_prod, Fin.prod_univ_six, x2_eq]
      have k : ∀ A B C D E F : T3, A * B * C * D * E * F = E * F * (D * C) * (A * B) := fun _ _ _ _ _ _ => by ring
      exact congrArg (fun y : T3 => y n) (k _ _ _ _ _ _)) hs
  exact ⟨_, one_U6' (h := fun i (p : GLab N × JLab N) => nJ K X J p.1 p.2 * jD1 K.b X i p.2 p.1) (stJ K) (phV_vx W0 2) vg hh hp h1, h2⟩

end Lines

end YMFlow.M3.Proofs.Ends

module

public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Ward.RV2
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Lib.Ward.PI1
public import YMFlow.Lib.Misc.PI1
public import YMFlow.Lib.Ward.PK3
public import YMFlow.Lib.OneStep.OneStep01

/-!
# YMFlow.Lib.Ward.RV3

Library subject `Ward`: the derivatives of a local action `Σ_x Σ_X a_X ∘ θ_x` at `U^{(t)}` have the properties
`VOk` of the coefficients of a vertex.

* `VOk.of_fun`: `VOk` from covariance and invariance of functions of `t` near `t = 0`; `dec_of_list`: the decay from the first slot.
* `PhL_exp_le`: exponential decay of the vertices of `W`, with a rate which depends only on the rate `c` of `W` (`LocalTerms.summable`).
* `vok_PhL`: the vertices of `W` of every order `≥ 1` on one lattice; `VOk.fine`: the fine lattice in coarse units.
* `extS`, `VOk.ext`: the extension by zero to a larger set of sites.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter YMFlow YMFlow.M3
open YMFlow.Lib.Taylor (phT dD tTerm Mv AllIn)
open YMFlow.Lib.SUChart (Ex)
variable {N : ℕ}

/-! ## From functions of `t` -/

theorem smul_one_mul_T3 (a : ℝ) (b : T3) : (a • (1 : T3)) * b = a • b := by
  refine T3.ext3 ?_ ?_ ?_ <;> simp

section OfFun

variable {X : Lie N} {S : Type} {dS : SiteData S} {m : ℕ}

/-- `VOk` for the `2`-jets at `t = 0` of functions which are covariant and invariant for small `t`. -/
theorem VOk.of_fun {G : (Fin m → S × LieIdx N) → ℝ → ℝ} (cd : ∀ cfg, ContDiffAt ℝ 2 (G cfg) 0)
    (cv : ∀ (u : Pt ℤ) (s : Fin m → S) (α : Fin m → LieIdx N), ∀ᶠ t in 𝓝 (0 : ℝ), G (fun r => (dS.shift u (s r), α r)) t =
      ∑ β : Fin m → LieIdx N, (∏ r, phT X t u (dS.pos (s r)) (β r) (α r)) * G (fun r => (s r, β r)) t)
    (rot : ∀ (x : ℝ) (s : Fin m → S) (α : Fin m → LieIdx N), ∀ᶠ t in 𝓝 (0 : ℝ),
      ∑ β : Fin m → LieIdx N, (∏ r, Ex X x (β r) (α r)) * G (fun r => (s r, β r)) t = G (fun r => (s r, α r)) t)
    (dec : ∃ c : ℝ, 0 < c ∧ ∀ (r₀ : Fin m) (s₀ : S), ∃ C : ℝ, ∀ (s : Fin m → S) (α : Fin m → LieIdx N), s r₀ = s₀ → ∀ r,
      n3 (tT (G fun r => (s r, α r))) ≤ C * Real.exp (-(c * enorm4 (dS.pos (s r) - dS.pos s₀)))) :
    VOk X dS fun (_ : Unit) cfg => tT (G cfg) where
  cv _ u s α := by
    have sph : ∀ β : Fin m → LieIdx N, ContDiff ℝ 2 fun t => ∏ r, phT X t u (dS.pos (s r)) (β r) (α r) := fun β =>
      contDiff_prod fun r _ => contDiff_phT X u _ _ _
    refine (tT_congr (cv u s α)).trans ?_
    rw [tT_sum _ (fun (β : Fin m → LieIdx N) t => (∏ r, phT X t u (dS.pos (s r)) (β r) (α r)) * G (fun r => (s r, β r)) t)
      fun β => (sph β).contDiffAt.mul (cd _)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [tT_mul (sph β).contDiffAt (cd _), tT_prod _ fun r => contDiff_phT X u _ _ _]
  rot _ x s α := by
    refine Eq.trans ?_ (tT_congr (rot x s α))
    rw [tT_sum _ (fun (β : Fin m → LieIdx N) t => (∏ r, Ex X x (β r) (α r)) * G (fun r => (s r, β r)) t)
      fun β => contDiffAt_const.mul (cd _)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [tT_mul contDiffAt_const (cd _), tT_const, smul_one_mul_T3]
  dec := by
    obtain ⟨c, hc, hd⟩ := dec
    exact ⟨c, hc, fun r₀ s₀ => (hd r₀ s₀).imp fun C hC _ => hC⟩

/-- For a function of the list of the labels which does not depend on their order it suffices to have the decay from the first label. -/
theorem dec_of_list {Φ : List (S × LieIdx N) → T3} (hp : ∀ l l', l.Perm l' → Φ l = Φ l') {c : ℝ}
    (hd : ∀ i : S × LieIdx N, ∃ C, ∀ l : List (S × LieIdx N), l.length = m → ∀ j ∈ i :: l,
      n3 (Φ (i :: l)) ≤ C * Real.exp (-(c * enorm4 (dS.pos j.1 - dS.pos i.1)))) (r₀ : Fin (m + 1)) (s₀ : S) :
    ∃ C : ℝ, ∀ (s : Fin (m + 1) → S) (α : Fin (m + 1) → LieIdx N), s r₀ = s₀ → ∀ r,
      n3 (Φ (List.ofFn fun r => (s r, α r))) ≤ C * Real.exp (-(c * enorm4 (dS.pos (s r) - dS.pos s₀))) := by
  classical
  choose C hC using hd
  refine ⟨∑ a, |C (s₀, a)|, fun s α hs r => ?_⟩
  subst hs
  set l := List.ofFn fun r => (s r, α r) with hl
  have h0 : (s r₀, α r₀) ∈ l := List.mem_ofFn.2 ⟨r₀, rfl⟩
  have hr : (s r, α r) ∈ l := List.mem_ofFn.2 ⟨r, rfl⟩
  have hq := List.perm_cons_erase h0
  have hlen : (l.erase (s r₀, α r₀)).length = m := by
    rw [List.length_erase_of_mem h0, hl, List.length_ofFn]; rfl
  rw [hp _ _ hq]
  refine (hC _ _ hlen _ (hq.mem_iff.1 hr)).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |C (s r₀, a)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (α r₀)))

end OfFun

/-! ## Exponential decay of the vertices of a local action -/

section Decay

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- The terms which contain `e`, with the weight `exp(c d(X)/2)` and a power. -/
theorem summable_mem_exp_cNorm (W : LocalTerms N c Cj) (e : Link ℤ) (Q k : ℕ) :
    Summable fun p : Pt ℤ × Finset (Link ℤ) => if e ∈ shiftLinks p.1 p.2 then
      (1 + (dOrigin p.2 : ℝ)) ^ Q * Real.exp (c / 2 * dOrigin p.2) * (cNorm (W.a p.2) p.2 k).toReal else 0 := by
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := c / 2) (by have := W.c_pos; positivity) (Q + 4)
  refine YMFlow.Lib.Taylor.summable_mem_weight_Ward e
    (fun X => (1 + (dOrigin X : ℝ)) ^ Q * Real.exp (c / 2 * dOrigin X) * (cNorm (W.a X) X k).toReal) (fun X => by positivity) ?_
  refine Summable.of_nonneg_of_le (fun X => by positivity) (fun X => ?_)
    ((YMFlow.Lib.OneStep.summable_cNorm_weight W k).mul_left (64 * A))
  set d : ℝ := (dOrigin X : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : (X.card : ℝ) ≤ 64 * (1 + d) ^ 4 := YMFlow.Lib.Graphs.card_le_ball_CriticalField X
  have hcn : 0 ≤ (cNorm (W.a X) X k).toReal := ENNReal.toReal_nonneg
  have e2 : Real.exp (c * d) = Real.exp (c / 2 * d) * Real.exp (c / 2 * d) := by rw [← Real.exp_add]; congr 1; ring
  calc (X.card : ℝ) * ((1 + d) ^ Q * Real.exp (c / 2 * d) * (cNorm (W.a X) X k).toReal)
      ≤ (64 * (1 + d) ^ 4) * ((1 + d) ^ Q * Real.exp (c / 2 * d) * (cNorm (W.a X) X k).toReal) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 64 * (1 + d) ^ (Q + 4) * (Real.exp (c / 2 * d) * (cNorm (W.a X) X k).toReal) := by ring
    _ ≤ 64 * (A * Real.exp (c / 2 * d)) * (Real.exp (c / 2 * d) * (cNorm (W.a X) X k).toReal) := by
        have := hA d hd
        gcongr
    _ = 64 * A * (Real.exp (c * d) * (cNorm (W.a X) X k).toReal) := by rw [e2]; ring

/-- The majorant of the vertices with the weight `exp(c d(X)/2)` is summable. -/
theorem summable_Mv_exp (W : LocalTerms N c Cj) (X : Lie N) (L : ℕ) (e : Link ℤ) :
    Summable fun p => Mv W X L e p * Real.exp (c / 2 * dOrigin p.2) := by
  set A := (3 * YMFlow.Lib.Taylor.cA (adMat X) * Fintype.card (LieIdx N)) ^ L * (2 * (1 + |(e.1 0 : ℝ)|)) ^ (2 * L)
  have hA : 0 ≤ A := by have := YMFlow.Lib.Taylor.cA_nonneg (adMat X); positivity
  have key : ∀ k : ℕ, Summable fun p : Pt ℤ × Finset (Link ℤ) =>
      A * (YMFlow.Lib.Taylor.vT_Ward W X (e, 0) L k p * ((1 + (dOrigin p.2 : ℝ)) ^ (2 * L) * Real.exp (c / 2 * dOrigin p.2))) := by
    intro k
    refine Summable.mul_left A ?_
    refine ((summable_mem_exp_cNorm W e (k + L + 2 * L) (k + L)).mul_left
      (((k + L).factorial : ℝ) * (YMFlow.Lib.Taylor.MLg N (k + L) * ((1 + |(e.1 0 : ℝ)| * ‖X‖) * (1 + 2 * ‖X‖))) ^ (k + L))).congr fun p => ?_
    unfold YMFlow.Lib.Taylor.vT_Ward
    split_ifs <;> ring
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (YMFlow.Lib.Taylor.Mv_nonneg W X L e p) (by positivity)) (fun p => ?_)
    (((key 0).add (key 1)).add (key 2))
  set d : ℝ := (dOrigin p.2 : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : (2 + |(e.1 0 : ℝ)| + 2 * d) ^ (2 * L) ≤ (2 * (1 + |(e.1 0 : ℝ)|)) ^ (2 * L) * (1 + d) ^ (2 * L) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith [abs_nonneg (e.1 0 : ℝ)]
  have v0 := YMFlow.Lib.Taylor.vT_nonneg W X (e, 0) L 0 p
  have v1 := YMFlow.Lib.Taylor.vT_nonneg W X (e, 0) L 1 p
  have v2 := YMFlow.Lib.Taylor.vT_nonneg W X (e, 0) L 2 p
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  unfold Mv
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith))
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  ring

/-- **Exponential decay of the vertices of `W`**, from the first label. -/
theorem PhL_exp_le (W : LocalTerms N c Cj) (X : Lie N) (m : ℕ) (i : FLab N) : ∃ C, ∀ l : List (FLab N), l.length = m →
    ∀ j ∈ i :: l, n3 (tT (PhL W X (i :: l))) ≤ C * Real.exp (-(c / 16 * enorm4 (midpt j.1 - midpt i.1))) := by
  classical
  have hc := W.c_pos
  set L := enorm4 (midpt i.1) + l1L i.1 + 2 with hL
  have hs := (summable_Mv_exp W X (m + 1) i.1).mul_left (Real.exp (c / 16 * L))
  refine ⟨3 * ((Fintype.card (Fin (m + 1) → LieIdx N) : ℝ) *
    ∑' p, Real.exp (c / 16 * L) * (Mv W X (m + 1) i.1 p * Real.exp (c / 2 * dOrigin p.2))), fun l hl j hj => ?_⟩
  subst hl
  have hn : ∀ n : Fin 3, |tT (PhL W X (i :: l)) n| ≤ (Fintype.card (Fin (l.length + 1) → LieIdx N) : ℝ) *
      ∑' p, (if AllIn ((i :: l).map dL) p then Mv W X (l.length + 1) i.1 p else 0) := fun n => by
    rw [tT_apply]
    have := abs_tc_vertex_le' W X (dL i) (l.map dL) (fun j => by
      have : ((dL i :: l.map dL).get j) ∈ (i :: l).map dL := List.get_mem _ _
      obtain ⟨q, _, hq⟩ := List.mem_map.1 this
      rw [← hq]; exact (YMFlow.Lib.SUChart.norm_lieBasis _).le) n
    simp only [List.length_cons, List.length_map] at this
    exact this
  set D := enorm4 (midpt j.1 - midpt i.1)
  have hp : ∀ p, AllIn ((i :: l).map dL) p → Real.exp (c / 16 * D) ≤ Real.exp (c / 16 * L) * Real.exp (c / 2 * dOrigin p.2) :=
    fun p hp => by
      have hm : ∀ q ∈ (i :: l).map dL, q.1 ∈ shiftLinks p.1 p.2 := fun q hq => by
        obtain ⟨n, hn⟩ := List.get_of_mem hq; rw [← hn]; exact hp n
      have h1 := enorm4_midpt_le (hm (dL i) (List.mem_map_of_mem List.mem_cons_self)) (hm (dL j) (List.mem_map_of_mem hj))
      have h2 := YMFlow.Lib.Taylor.enorm4_add_le (midpt j.1) (-midpt i.1)
      rw [YMFlow.Lib.Taylor.enorm4_neg, ← sub_eq_add_neg] at h2
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : D ≤ L + 8 * dOrigin p.2 := by rw [hL]; linarith
      calc c / 16 * D ≤ c / 16 * (L + 8 * dOrigin p.2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
  have h0 : ∀ p, 0 ≤ (if AllIn ((i :: l).map dL) p then Mv W X (l.length + 1) i.1 p else 0) := fun p => by
    split_ifs; exacts [YMFlow.Lib.Taylor.Mv_nonneg _ _ _ _ _, le_rfl]
  have hs1 : Summable fun p => (if AllIn ((i :: l).map dL) p then Mv W X (l.length + 1) i.1 p else 0) :=
    Summable.of_nonneg_of_le h0 (fun p => by split_ifs; exacts [le_rfl, YMFlow.Lib.Taylor.Mv_nonneg _ _ _ _ _])
      (YMFlow.Lib.Taylor.summable_Mv W X (l.length + 1) i.1)
  have key : n3 (tT (PhL W X (i :: l))) * Real.exp (c / 16 * D) ≤ 3 * ((Fintype.card (Fin (l.length + 1) → LieIdx N) : ℝ) *
      ∑' p, Real.exp (c / 16 * L) * (Mv W X (l.length + 1) i.1 p * Real.exp (c / 2 * dOrigin p.2))) := by
    refine (mul_le_mul_of_nonneg_right (n3_le_of _ _ hn) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← tsum_mul_right]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by norm_num)
    refine (hs1.mul_right _).tsum_le_tsum (fun p => ?_) hs
    have hM := YMFlow.Lib.Taylor.Mv_nonneg W X (l.length + 1) i.1 p
    split_ifs with h
    · calc Mv W X (l.length + 1) i.1 p * Real.exp (c / 16 * D)
          ≤ Mv W X (l.length + 1) i.1 p * (Real.exp (c / 16 * L) * Real.exp (c / 2 * dOrigin p.2)) :=
            mul_le_mul_of_nonneg_left (hp p h) hM
        _ = _ := by ring
    · rw [zero_mul]; positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact key

end Decay

/-! ## The vertices of a local action on one lattice -/

section One

variable {c : ℝ} {Cj : ℕ → ℝ}

theorem PhL_perm (W : LocalTerms N c Cj) (X : Lie N) {l l' : List (FLab N)} (h : l.Perm l') (t : ℝ) :
    PhL W X l t = PhL W X l' t :=
  tsum_congr fun p => YMFlow.Lib.Taylor.dD_perm _ (h.map dL) 0 (YMFlow.Lib.Taylor.term_SmL W X t p _ _)

theorem contDiff_PhL (W : LocalTerms N c Cj) (X : Lie N) (m : ℕ) (cfg : Fin (m + 1) → FLab N) (n : ℕ) :
    ContDiff ℝ n (PhL W X (List.ofFn cfg)) := by
  rw [List.ofFn_succ]
  exact YMFlow.Lib.Taylor.contDiff_tsum_dD W X _ _ n

/-- **The vertices of `W` of every order `≥ 1` on one lattice.** -/
theorem vok_PhL (W : LocalTerms N c Cj) (X : Lie N) (m : ℕ) :
    VOk X linkSites fun (_ : Unit) (cfg : Fin (m + 1) → FLab N) => tT (PhL W X (List.ofFn cfg)) := by
  have hd : ∀ i : FLab N, ∃ C, ∀ l : List (FLab N), l.length = m → ∀ j ∈ i :: l, n3 (tT (PhL W X (i :: l))) ≤
      C * Real.exp (-(c / 16 * enorm4 (linkSites.pos j.1 - linkSites.pos i.1))) := fun i => PhL_exp_le W X m i
  have hp : ∀ l l' : List (FLab N), l.Perm l' → tT (PhL W X l) = tT (PhL W X l') := fun l l' h =>
    congrArg tT (funext fun t => PhL_perm W X h t)
  have hdec := fun r₀ s₀ => dec_of_list (dS := linkSites) (m := m) (Φ := fun l => tT (PhL W X l)) hp hd r₀ s₀
  refine VOk.of_fun (fun cfg => (contDiff_PhL W X m cfg 2).contDiffAt) (fun u s α => Eventually.of_forall fun t => ?_)
    (fun x s α => Eventually.of_forall fun t => ?_) ⟨c / 16, by have := W.c_pos; positivity, hdec⟩
  · simp only [PhL_ofFn]
    exact YMFlow.Lib.Taylor.transDerivW_shift_basis W X t u s α
  · have h1 := transDerivW_rot W X t x s fun i => lieBasis N (α i)
    have h2 := YMFlow.Lib.Taylor.transDerivW_matAct W X t s (fun _ => Ex X x) α
    have h3 : ∀ β : Fin (m + 1) → LieIdx N, PhL W X (List.ofFn fun r => (s r, β r)) t =
        transDerivW W X t s fun i => lieBasis N (β i) := fun β => PhL_ofFn W X (fun r => (s r, β r)) t
    rw [h3 α, ← h1, h2]
    exact Finset.sum_congr rfl fun β _ => by rw [h3 β]

/-- **`phiVert`** (`Φ', 𝒦, Φ''', Φ''''` on one lattice), every order `≥ 1`. -/
theorem vok_phiVert (W : LocalTerms N c Cj) (X : Lie N) (m : ℕ) :
    VOk X linkSites fun (_ : Unit) (cfg : Fin (m + 1) → FLab N) => T3.mk (phiVert W X cfg) := by
  have e : (fun (_ : Unit) (cfg : Fin (m + 1) → FLab N) => T3.mk (phiVert W X cfg)) =
      fun _ cfg => tT (PhL W X (List.ofFn cfg)) := by
    funext _ cfg
    rw [show PhL W X (List.ofFn cfg) = _ from funext fun t => PhL_ofFn W X cfg t]
    rfl
  rw [e]; exact vok_PhL W X m

end One

/-! ## The fine lattice in coarse units, and extensions by zero -/

theorem Ex_fineX {b : ℕ} (hb : 0 < b) (X : Lie N) (x : ℝ) : Ex (fineX b X) ((b : ℝ) ^ 2 * x) = Ex X x := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold Ex fineX
  rw [YMFlow.Lib.SUChart.adMat_smul, smul_smul]
  congr 2
  field_simp

section Transfer

variable {X : Lie N} {ι : Type*} {m : ℕ}

/-- **The fine lattice in coarse units.** -/
theorem VOk.fine {b : ℕ} (hb : 0 < b) {V : ι → (Fin m → FLab N) → T3} (h : VOk (fineX b X) linkSites V) :
    VOk X (fineLinkSites b) V where
  cv i u s α := by
    refine (h.cv i (coarseZ b u) s α).trans (Finset.sum_congr rfl fun β _ => congrArg₂ (· * ·) ?_ rfl)
    refine Finset.prod_congr rfl fun r _ => congrArg tT (funext fun t => ?_)
    rw [phT_fine hb]; rfl
  rot i x s α := by
    rw [← h.rot i ((b : ℝ) ^ 2 * x) s α]
    simp only [Ex_fineX hb]
  dec := by
    obtain ⟨c, hc, hd⟩ := h.dec
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    refine ⟨b * c, by positivity, fun r₀ s₀ => (hd r₀ s₀).imp fun C hC i s α hs r => (hC i s α hs r).trans (le_of_eq ?_)⟩
    congr 3
    show c * enorm4 (midpt (s r) - midpt s₀) = b * c * enorm4 ((b : ℝ)⁻¹ • midpt (s r) - (b : ℝ)⁻¹ • midpt s₀)
    rw [← smul_sub, YMFlow.Lib.Misc.enorm4_smul (by positivity)]
    field_simp

variable {S T : Type}

open Classical in
/-- The extension by zero of a function of the configurations of sites `S` to sites `T ⊃ S` (`j` the inclusion). -/
def extS {R : Type*} [Zero R] (j : S → T) (V : (Fin m → S × LieIdx N) → R) (cfg : Fin m → T × LieIdx N) : R :=
  if h : ∃ s : Fin m → S, ∀ r, j (s r) = (cfg r).1 then V fun r => (h.choose r, (cfg r).2) else 0

theorem extS_apply {R : Type*} [Zero R] {j : S → T} (hj : Function.Injective j) (V : (Fin m → S × LieIdx N) → R) (s : Fin m → S)
    (α : Fin m → LieIdx N) : extS j V (fun r => (j (s r), α r)) = V fun r => (s r, α r) := by
  have h : ∃ s' : Fin m → S, ∀ r, j (s' r) = ((fun r => (j (s r), α r)) r : T × LieIdx N).1 := ⟨s, fun _ => rfl⟩
  unfold extS
  rw [dif_pos h]
  have e : h.choose = s := funext fun r => hj (h.choose_spec r)
  rw [e]

theorem extS_off {R : Type*} [Zero R] {j : S → T} (V : (Fin m → S × LieIdx N) → R) {cfg : Fin m → T × LieIdx N}
    (h : ¬∃ s : Fin m → S, ∀ r, j (s r) = (cfg r).1) : extS j V cfg = 0 := dif_neg h

/-- **Extension by zero** along an inclusion of sites which commutes with the positions and the translations. -/
theorem VOk.ext {dS : SiteData S} {dT : SiteData T} (hT : SOk dT) {j : S → T} (hj : Function.Injective j)
    (hpos : ∀ s, dT.pos (j s) = dS.pos s) (hsh : ∀ u s, dT.shift u (j s) = j (dS.shift u s))
    {V : ι → (Fin m → S × LieIdx N) → T3} (h : VOk X dS V) : VOk X dT fun i cfg => extS j (V i) cfg where
  cv i u s α := by
    by_cases q : ∃ s' : Fin m → S, ∀ r, j (s' r) = s r
    · obtain ⟨s', hs⟩ := q
      obtain rfl : s = fun r => j (s' r) := funext fun r => (hs r).symm
      simp only [hsh, hpos]
      rw [extS_apply hj (V i) fun r => dS.shift u (s' r), h.cv]
      exact Finset.sum_congr rfl fun β _ => by rw [extS_apply hj]
    · have q' : ¬∃ s' : Fin m → S, ∀ r, j (s' r) = dT.shift u (s r) := fun ⟨s', hs⟩ =>
        q ⟨fun r => dS.shift (-u) (s' r), fun r => by rw [← hsh, hs, hT.neg]⟩
      rw [extS_off _ q']
      exact (Finset.sum_eq_zero fun β _ => by rw [extS_off _ q, mul_zero]).symm
  rot i x s α := by
    by_cases q : ∃ s' : Fin m → S, ∀ r, j (s' r) = s r
    · obtain ⟨s', hs⟩ := q
      obtain rfl : s = fun r => j (s' r) := funext fun r => (hs r).symm
      rw [extS_apply hj, ← h.rot i x]
      exact Finset.sum_congr rfl fun β _ => by rw [extS_apply hj]
    · rw [extS_off _ q]
      exact Finset.sum_eq_zero fun β _ => by rw [extS_off _ q, smul_zero]
  dec := by
    obtain ⟨c, hc, hd⟩ := h.dec
    refine ⟨c, hc, fun r₀ t₀ => ?_⟩
    by_cases q₀ : ∃ s₀, j s₀ = t₀
    · obtain ⟨s₀, rfl⟩ := q₀
      obtain ⟨C, hC⟩ := hd r₀ s₀
      refine ⟨|C|, fun i s α hs r => ?_⟩
      by_cases q : ∃ s' : Fin m → S, ∀ r, j (s' r) = s r
      · obtain ⟨s', hs'⟩ := q
        obtain rfl : s = fun r => j (s' r) := funext fun r => (hs' r).symm
        rw [extS_apply hj, hpos, hpos]
        exact (hC i s' α (hj hs) r).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
      · rw [extS_off _ q, n3_zero]; positivity
    · refine ⟨0, fun i s α hs r => ?_⟩
      rw [extS_off _ fun ⟨s', hs'⟩ => q₀ ⟨s' r₀, (hs' r₀).trans hs⟩, n3_zero, zero_mul]

end Transfer

end YMFlow.Lib.Ward

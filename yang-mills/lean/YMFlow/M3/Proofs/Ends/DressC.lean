module

public import YMFlow.M3.Proofs.Ends.DressB

/-!
# l.ends, helper: the cubic graph of a dressed line (B:607-620)

With `r = Ξ G Ξ*` the cubic graph of the vertices `V` and the lines `r` is a sum over the slots of `V` and the retained labels. With the cutoff at
the slots it is the graph on the left (`cub_slots`), with the cutoff at the retained labels it is the graph of the vertices `V ∘ Ξ` and the lines
`G` (`cub_ret`). The difference (`cub_dress`) has the weight `ψ(slots) - ψ(retained labels)`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I : Type}

theorem tri4 (x y v : Dir → ℝ) : enorm4 (x - v) ≤ enorm4 (x - y) + enorm4 (y - v) := by
  have := YMFlow.Lib.Taylor.enorm4_add_le (x - y) (y - v)
  rwa [sub_add_sub_cancel] at this

theorem Vx.tr {L : (Fin 2 → S × LieIdx N) → T3} (hL : Vx X dS L) : Vx X dS (tr L) := by
  have h := hL.equiv (Equiv.swap (0 : Fin 2) 1)
  have e : (fun g : Fin 2 → S × LieIdx N => L fun r => g (Equiv.swap (0 : Fin 2) 1 r)) = Ends.tr L := by
    funext g; exact congrArg L (funext fun r => by fin_cases r <;> rfl)
  rwa [e] at h

/-- A vertex with a kernel at every slot. -/
@[expose] def dvx [Fintype I] (V : (I → S × LieIdx N) → T3) (L : I → (Fin 2 → S × LieIdx N) → T3) (g : I ⊕ I → S × LieIdx N) : T3 :=
  V (fun r => g (.inl r)) * ∏ r, L r ![g (.inl r), g (.inr r)]

theorem fd_dress [Fintype I] {c : ℝ} (hc : 0 ≤ c) {K K' : ℕ} {A A' : ℝ} {V : (I → S × LieIdx N) → T3} {L : I → (Fin 2 → S × LieIdx N) → T3}
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (hV : Fd dS c K A V) (hL : ∀ r, Ln dS c K' A' (L r)) :
    Fd dS c (Fintype.card I * K + K') (A * A' ^ Fintype.card I) (dvx V L) := fun g r s => by
  classical
  have w0 : 0 ≤ wg dS g := zero_le_one.trans (one_le_wg g)
  set d : I → ℝ := fun r => enorm4 (dS.pos (g (.inl r)).1 - dS.pos (g (.inr r)).1) with hd
  have d0 : ∀ r, 0 ≤ d r := fun r => enorm4_nonneg _
  have dS1 : ∀ r, d r ≤ ∑ r, d r := fun r => Finset.single_le_sum (f := d) (fun i _ => d0 i) (Finset.mem_univ r)
  have dS2 : ∀ a b, a ≠ b → d a + d b ≤ ∑ r, d r := fun a b h => by
    rw [← Finset.sum_pair h]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => d0 _
  have h2 := ln_ed (I := I) hL g
  rw [el_rungs] at h2
  have key : ∀ a b : I, enorm4 (dS.pos (g r).1 - dS.pos (g s).1) ≤ enorm4 (dS.pos (g (.inl a)).1 - dS.pos (g (.inl b)).1) + ∑ r, d r →
      n3 (dvx V L g) ≤ A * A' ^ Fintype.card I * wg dS g ^ (Fintype.card I * K + K') * Real.exp (-(c * enorm4 (dS.pos (g r).1 - dS.pos (g s).1))) :=
    fun a b hab => by
    have h1 : n3 (V fun r => g (.inl r)) ≤ A * wg dS g ^ (Fintype.card I * K) * Real.exp (-(c * enorm4 (dS.pos (g (.inl a)).1 - dS.pos (g (.inl b)).1))) :=
      (hV _ a b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
        rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_one.trans (one_le_wg _)) (wg_comp (J := I) Sum.inl g) K) hA) (Real.exp_pos _).le)
    refine (n3_mul_le _ _).trans ((mul_le_mul h1 h2 (n3_nonneg _) (by positivity)).trans ?_)
    rw [pow_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hab hc))) (by positivity))
    rw [mul_add, neg_add, Real.exp_add]; ring
  have z0 : ∀ a b : I, 0 ≤ enorm4 (dS.pos (g (.inl a)).1 - dS.pos (g (.inl b)).1) := fun a b => enorm4_nonneg _
  have sz : 0 ≤ ∑ r, d r := Finset.sum_nonneg fun r _ => d0 r
  have e0 : enorm4 (0 : Dir → ℝ) = 0 := YMFlow.Lib.Misc.enorm4_zero
  have fl : ∀ a, enorm4 (dS.pos (g (.inr a)).1 - dS.pos (g (.inl a)).1) = d a := fun a => YMFlow.Lib.Misc.enorm4_sub_comm _ _
  rcases r with a | a <;> rcases s with b | b
  · exact key a b (le_add_of_nonneg_right sz)
  · exact key a b ((tri4 _ (dS.pos (g (.inl b)).1) _).trans (add_le_add le_rfl (dS1 b)))
  · refine key a b ((tri4 _ (dS.pos (g (.inl a)).1) _).trans ?_)
    rw [fl, add_comm]; exact add_le_add le_rfl (dS1 a)
  · refine key a b ?_
    by_cases q : a = b
    · subst q; rw [sub_self, e0]; exact add_nonneg (z0 _ _) sz
    · refine (tri4 _ (dS.pos (g (.inl a)).1) _).trans ((add_le_add (fl a).le (tri4 _ (dS.pos (g (.inl b)).1) _)).trans ?_)
      have := dS2 a b q
      have e : enorm4 (dS.pos (g (.inl b)).1 - dS.pos (g (.inr b)).1) = d b := rfl
      rw [e]; linarith

/-- The six ends of three lines. -/
@[expose] def eL : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 ≃ Fin 3 ⊕ Fin 3 :=
  Equiv.ofBijective (Sum.elim (Sum.elim ![.inl 0, .inr 0] ![.inl 1, .inr 1]) ![.inl 2, .inr 2]) (by decide)

theorem L3_app (hS : StOk N dS cp) {L : (Fin 2 → S × LieIdx N) → T3} (hL : Vx X dS L) {G : (Fin 2 → S × LieIdx N) → T3} (hG : Tp X dS G)
    (z : Fin 3 ⊕ Fin 3 → S × LieIdx N) : L3 ![app (fun _ => L) G, app (fun _ => L) G, app (fun _ => L) G] z = app (fun _ => L) (L3 ![G, G, G]) z := by
  have h2 : Tp X dS fun g : Fin 2 ⊕ Fin 2 → S × LieIdx N => G (fun r => g (.inl r)) * G fun r => g (.inr r) := hG.mul hG
  have e : L3 ![G, G, G] = fun z : Fin 3 ⊕ Fin 3 → S × LieIdx N =>
      (fun y : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → S × LieIdx N => (G (fun r => y (.inl (.inl r))) * G fun r => y (.inl (.inr r))) * G fun r => y (.inr r))
        fun r => z (eL r) := by
    funext z
    rw [L3_eq]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> exact congrArg G (funext fun r => by fin_cases r <;> rfl)
  rw [e, app_equiv eL (L := L) (fun y : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → S × LieIdx N =>
      (G (fun r => y (.inl (.inl r))) * G fun r => y (.inl (.inr r))) * G fun r => y (.inr r)),
    app_mul (G := fun g : Fin 2 ⊕ Fin 2 → S × LieIdx N => G (fun r => g (.inl r)) * G fun r => g (.inr r)) (app_sm hS hL h2.gb) (app_sm hS hL hG.gb),
    app_mul (app_sm hS hL hG.gb) (app_sm hS hL hG.gb), L3_eq]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;>
    exact congrArg (app (fun _ => L) G) (funext fun r => by fin_cases r <;> rfl)

/-- The slots and retained labels of the first vertex, then those of the second vertex. -/
@[expose] def eR : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) ≃ (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) := Equiv.sumSumSumComm (Fin 3) (Fin 3) (Fin 3) (Fin 3)

/-- The density over the slots (left) and the retained labels (right). -/
@[expose] def D12 (L : (Fin 2 → S × LieIdx N) → T3) (V : (Fin 3 → S × LieIdx N) → T3) (G : (Fin 2 → S × LieIdx N) → T3)
    (w : ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → S) → ℝ) (z : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → S × LieIdx N) : T3 :=
  w (fun r => (z r).1) • dens (fun _ => L) (VV V) (L3 ![G, G, G]) z

/-- The weight has the range `M`. -/
@[expose] def Cut12 (dS : SiteData S) (M : ℝ) (w : ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → S) → ℝ) : Prop :=
  ∀ s, w s ≠ 0 → ∃ a a' b b', enorm4 (dS.pos (s (eR (.inl a))) - dS.pos (s (eR (.inr b)))) ≤
    M + enorm4 (dS.pos (s (eR (.inl a))) - dS.pos (s (eR (.inl a')))) + enorm4 (dS.pos (s (eR (.inr b))) - dS.pos (s (eR (.inr b'))))

theorem D12_eq (L : (Fin 2 → S × LieIdx N) → T3) (V : (Fin 3 → S × LieIdx N) → T3) (G : (Fin 2 → S × LieIdx N) → T3)
    (w : ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → S) → ℝ) (z : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → S × LieIdx N) :
    D12 L V G w z = (w (fun r => (z r).1) • (dvx V (fun _ => L) (fun r => z (eR (.inl r))) * dvx V (fun _ => L) fun r => z (eR (.inr r)))) * L3 ![G, G, G] fun r => z (.inr r) := by
  unfold D12 dens dvx VV
  rw [Fintype.prod_sum_type, smT]
  refine congrArg _ ?_
  show (V fun r => z (.inl (.inl r))) * (V fun r => z (.inl (.inr r))) * (((∏ r : Fin 3, L ![z (.inl (.inl r)), z (.inr (.inl r))]) *
    ∏ r : Fin 3, L ![z (.inl (.inr r)), z (.inr (.inr r))]) * _) = ((V fun r => z (.inl (.inl r))) * ∏ r : Fin 3, L ![z (.inl (.inl r)), z (.inr (.inl r))]) *
    ((V fun r => z (.inl (.inr r))) * ∏ r : Fin 3, L ![z (.inl (.inr r)), z (.inr (.inr r))]) * _
  ring

variable {V : (Fin 3 → S × LieIdx N) → T3} {L G : (Fin 2 → S × LieIdx N) → T3}

/-- The density decays, linearly in the third power of the amplitude of the line, uniformly for the weights of range `M`. -/
theorem d12_fd (hV : Vx X dS V) (hL : Vx X dS L) (K : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ c : ℝ, 0 < c ∧ ∃ K' : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : (Fin 2 → S × LieIdx N) → T3) (A : ℝ) (w : ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → S) → ℝ), 0 ≤ A → Gb dS K A G → (∀ s, |w s| ≤ 1) →
      Cut12 dS M w → Fd dS c K' (C * A ^ 3) (D12 L V G w) := by
  obtain ⟨c₁, hc₁, K₁, A₁, hA₁, h₁⟩ := hV.fd
  obtain ⟨c₂, hc₂, K₂, A₂, hA₂, h₂⟩ := hL.ln2
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hd := fd_dress hc.le hA₁ hA₂ (h₁.weak hA₁ (min_le_left _ _) le_rfl le_rfl) fun _ => h₂.weak hA₂ (min_le_right _ _)
  set K₃ := Fintype.card (Fin 3) * K₁ + K₂
  set A₃ := A₁ * A₂ ^ Fintype.card (Fin 3)
  have hA₃ : 0 ≤ A₃ := by positivity
  obtain ⟨K₄, C, hC, hg⟩ := cut_glue N dS (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) hc K₃ hM
  refine ⟨min c₁ c₂ / 2, half_pos hc, Fintype.card ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) * K₄ +
    (Fintype.card (Fin 2) * K + Fintype.card (Fin 2) * K + Fintype.card (Fin 2) * K), C * (A₃ * A₃), by positivity, fun G A w hA hG hw hcut => ?_⟩
  have h3 := hg A₃ A₃ (dvx V fun _ => L) (dvx V fun _ => L) (fun z => w fun r => (z (eR.symm r)).1) hA₃ hA₃ hd hd (fun _ => hw _) fun z q => by
    obtain ⟨a, a', b, b', h⟩ := hcut _ q
    refine ⟨a, a', b, b', ?_⟩
    simpa only [Equiv.symm_apply_apply] using h
  have h4 := h3.pull (by positivity) eR.surjective
  have hl : ∀ i : Fin 3, Gb dS (Fintype.card (Fin 2) * K) A fun z : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → S × LieIdx N => G ![z (.inr (.inl i)), z (.inr (.inr i))] :=
    fun i z => by
      have e : (fun r => z ((![.inr (.inl i), .inr (.inr i)] : Fin 2 → (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) r)) = ![z (.inr (.inl i)), z (.inr (.inr i))] := by
        funext r; fin_cases r <;> rfl
      exact (congrArg (fun y => n3 (G y)) e).symm.trans_le (hG.pull hA (![.inr (.inl i), .inr (.inr i)] : Fin 2 → (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) z)
  have h5 := h4.mul (((hl 0).mul (hl 1) hA).mul (hl 2) (by positivity)) (by positivity)
  intro z r s
  refine le_trans (le_of_eq ?_) ((h5 z r s).trans (le_of_eq (by ring)))
  rw [D12_eq, L3_eq]
  refine congrArg n3 (congrArg (· * _) (congrArg (· • _) (congrArg w (funext fun r => ?_))))
  show (z r).1 = (z (eR (eR.symm r))).1
  rw [Equiv.apply_symm_apply]

theorem D12_dn (hV : Vx X dS V) (hL : Vx X dS L) (hG : Tp X dS G) {w : ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → S) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hi : ∀ u s, w (fun r => dS.shift u (s r)) = w s) (hw : ∀ s, |w s| ≤ 1) (hcut : Cut12 dS M w) : Dn dS (D12 L V G w) where
  inv := (dens_inv (vv_cv hV) (fun _ => hL.cv) (L3_tp fun i => by fin_cases i <;> exact hG).cv).smul hi
  fd := by
    obtain ⟨K, A, hA, hG⟩ := hG.gb
    obtain ⟨c, hc, K', C, hC, h⟩ := d12_fd hV hL K hM
    exact ⟨c, hc, K', C * A ^ 3, by positivity, h G A w hA hG hw hcut⟩

/-! ## The two graphs -/

variable {ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ}

theorem cut_slots {M : ℝ} (h : ∀ s, ψ s ≠ 0 → ∀ a b, ∃ a' b', enorm4 (dS.pos (s (.inl a)) - dS.pos (s (.inr b))) ≤
    M + enorm4 (dS.pos (s (.inl a)) - dS.pos (s (.inl a'))) + enorm4 (dS.pos (s (.inr b)) - dS.pos (s (.inr b')))) :
    Cut12 dS M fun s => ψ fun r => s (.inl r) := fun s hs => by
  obtain ⟨a', b', h⟩ := h _ hs 0 0
  exact ⟨.inl 0, .inl a', .inl 0, .inl b', h⟩

theorem cut_ret {M : ℝ} (h : ∀ s, ψ s ≠ 0 → ∀ a b, ∃ a' b', enorm4 (dS.pos (s (.inl a)) - dS.pos (s (.inr b))) ≤
    M + enorm4 (dS.pos (s (.inl a)) - dS.pos (s (.inl a'))) + enorm4 (dS.pos (s (.inr b)) - dS.pos (s (.inr b')))) :
    Cut12 dS M fun s => ψ fun r => s (.inr r) := fun s hs => by
  obtain ⟨a', b', h⟩ := h _ hs 0 0
  exact ⟨.inr 0, .inr a', .inr 0, .inr b', h⟩

theorem slots_dn (hV : Vx X dS V) (hL : Vx X dS L) (hG : Tp X dS G) (hψ : CutOk dS ψ) : Dn dS (D12 L V G fun s => ψ fun r => s (.inl r)) := by
  obtain ⟨M, hM, h⟩ := hψ.cut
  exact D12_dn hV hL hG hM (fun u s => hψ.inv u _) (fun _ => hψ.le _) (cut_slots h)

theorem ret_dn (hV : Vx X dS V) (hL : Vx X dS L) (hG : Tp X dS G) (hψ : CutOk dS ψ) : Dn dS (D12 L V G fun s => ψ fun r => s (.inr r)) := by
  obtain ⟨M, hM, h⟩ := hψ.cut
  exact D12_dn hV hL hG hM (fun u s => hψ.inv u _) (fun _ => hψ.le _) (cut_ret h)

theorem cub_slots (hS : StOk N dS cp) (hV : Vx X dS V) (hL : Vx X dS L) (hG : Tp X dS G) (hψ : CutOk dS ψ) :
    cub cp V ψ ![app (fun _ => L) G, app (fun _ => L) G, app (fun _ => L) G] = cs cp (.inl (.inl 0)) (D12 L V G fun s => ψ fun r => s (.inl r)) := by
  rw [(cs_iter ((slots_dn hV hL hG hψ).sc hS _)).2]
  refine cs_congr fun x _ => ?_
  have hs := app_sm hS hL (L3_tp (L := ![G, G, G]) fun i => by fin_cases i <;> exact hG).gb x
  rw [L3_app hS hL hG]
  unfold app
  rw [← hs.summable.tsum_mul_left (VV V x), ← tsum_smul_T3 (hs.mul_left _)]
  exact tsum_congr fun y => rfl

theorem VV_app (hS : StOk N dS cp) (hV : Vx X dS V) (hL : Vx X dS L) (x : Fin 3 ⊕ Fin 3 → S × LieIdx N) :
    (Sm fun y : Fin 3 ⊕ Fin 3 → S × LieIdx N => (∏ r, L ![x r, y r]) * VV V y) ∧ VV (app (fun _ => L) V) x = app (fun _ => L) (VV V) x :=
  ⟨app_sm hS hL (hV.tp.mul hV.tp).gb x, (app_mul (app_sm hS hL hV.tp.gb) (app_sm hS hL hV.tp.gb) x).symm⟩

theorem cub_ret (hS : StOk N dS cp) (hV : Vx X dS V) (hL : Vx X dS L) (hG : Tp X dS G) (hψ : CutOk dS ψ) :
    cub cp (app (fun _ => tr L) V) ψ ![G, G, G] = cs cp (.inl (.inl 0)) (D12 L V G fun s => ψ fun r => s (.inr r)) := by
  have hd := ret_dn hV hL hG hψ
  rw [← hd.relabel hS (Equiv.sumComm _ _) (.inl (.inl 0)) (.inl (.inl 0)), (cs_iter ((hd.equiv (Equiv.sumComm _ _)).sc hS _)).2]
  unfold cub
  refine cs_congr fun x _ => ?_
  obtain ⟨h3, e1⟩ := VV_app hS hV hL.tr x
  have h4 : Sm fun y : Fin 3 ⊕ Fin 3 → S × LieIdx N => ((∏ r, tr L ![x r, y r]) * VV V y) * L3 ![G, G, G] x := by
    simpa only [mul_comm] using h3.mul_left (L3 ![G, G, G] x)
  rw [e1]
  unfold app
  rw [← h3.summable.tsum_mul_right, ← tsum_smul_T3 h4]
  refine tsum_congr fun y => ?_
  show ψ (fun r => (x r).1) • _ = ψ (fun r => (x r).1) • (VV V y * ((∏ r, L ![y r, x r]) * L3 ![G, G, G] x))
  refine congrArg _ ?_
  simp only [tr_mk]
  ring

/-- **The cutoff at the slots and the cutoff at the retained labels.** -/
theorem cub_dress (hS : StOk N dS cp) (hV : Vx X dS V) (hL : Vx X dS L) (hG : Tp X dS G) (hψ : CutOk dS ψ) :
    cub cp V ψ ![app (fun _ => L) G, app (fun _ => L) G, app (fun _ => L) G] = cub cp (app (fun _ => tr L) V) ψ ![G, G, G] +
      cs cp (.inl (.inl 0)) (D12 L V G fun s => ψ (fun r => s (.inl r)) - ψ fun r => s (.inr r)) := by
  have h1 := slots_dn hV hL hG hψ
  have h2 := ret_dn hV hL hG hψ
  have e : cs cp (.inl (.inl 0)) (D12 L V G fun s => ψ (fun r => s (.inl r)) - ψ fun r => s (.inr r)) =
      cs cp (.inl (.inl 0)) (D12 L V G fun s => ψ fun r => s (.inl r)) + (-1 : ℝ) • cs cp (.inl (.inl 0)) (D12 L V G fun s => ψ fun r => s (.inr r)) := by
    rw [← h2.cs_const hS, ← h1.cs_add hS (h2.const _)]
    refine cs_congr fun z _ => ?_
    unfold D12
    module
  rw [cub_slots hS hV hL hG hψ, cub_ret hS hV hL hG hψ, e]
  module

/-! ## The quadratic and quartic terms -/

theorem cs_dress [Fintype I] [DecidableEq I] [Nonempty I] (hS : StOk N dS cp) {W G : (I → S × LieIdx N) → T3} (hW : Vx X dS W) (hL : Vx X dS L) (hG : Tp X dS G) (k : I) :
    cs cp k (fun x => W x * app (fun _ => L) G x) = cs cp k fun x => app (fun _ => tr L) W x * G x := by
  have hd : Dn dS (dens (fun _ => L) W G) := by
    refine ⟨dens_inv hW.cv (fun _ => hL.cv) hG.cv, ?_⟩
    obtain ⟨c₁, hc₁, K₁, A₁, hA₁, h₁⟩ := hW.fd
    obtain ⟨c₂, hc₂, K₂, A₂, hA₂, h₂⟩ := hL.ln2
    obtain ⟨K₃, A₃, hA₃, h₃⟩ := hG.gb
    have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
    have hd := fd_dress hc.le hA₁ hA₂ (h₁.weak hA₁ (min_le_left _ _) le_rfl le_rfl) fun _ => h₂.weak hA₂ (min_le_right _ _)
    have h := hd.mul (h₃.pull hA₃ (Sum.inr : I → I ⊕ I)) (by positivity)
    refine ⟨_, hc, _, _, by positivity, fun z r s => le_trans (le_of_eq (congrArg n3 ?_)) (h z r s)⟩
    exact (mul_assoc _ _ _).symm
  have h1 := hd.sc hS (.inl k)
  have h2 := hd.relabel hS (Equiv.sumComm I I) (.inl k) (.inl k)
  have h3 := (hd.equiv (Equiv.sumComm I I)).sc hS (.inl k)
  have e1 : cs cp k (fun x => W x * app (fun _ => L) G x) = cs cp (.inl k) (dens (fun _ => L) W G) := by
    rw [(cs_iter h1).2]
    refine cs_congr fun x _ => ?_
    exact ((app_sm hS hL hG.gb x).summable.tsum_mul_left (W x)).symm
  rw [e1, ← h2, (cs_iter h3).2]
  refine cs_congr fun x _ => ?_
  have hs := app_sm hS hL.tr hW.tp.gb x
  unfold app
  rw [← hs.summable.tsum_mul_right (G x)]
  refine tsum_congr fun y => ?_
  show W y * ((∏ r, L ![y r, x r]) * G x) = _
  simp only [tr_mk]
  ring

end YMFlow.M3.Proofs.Ends

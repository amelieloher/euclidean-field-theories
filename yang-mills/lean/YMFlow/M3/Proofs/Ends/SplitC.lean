module

public import YMFlow.M3.Proofs.Ends.SplitB

/-!
# l.ends, helper: the splitting of the matter part of `𝒱_R`

Step 3 of the proof (B:607-612). `mat` is the matter part of the functional with the line `r + g`, minus half the pairing of the tadpoles by
the gapped line `g`. It is the sum of the gapped part, of the one-lattice graphs with the line `r` and the retained vertices `W2r`, `F4r`
(B:578, B:581), and of an error in which every term has a gapped line and the factor `ψ - 1` (`mat_split`). The error is bounded linearly in
the size of `ψ - 1` (`err_le`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ}

/-- The vertices and the gapped line. -/
structure GOk (X : Lie N) (dS : SiteData S) (V : (Fin 3 → S × LieIdx N) → T3) (V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3)
    (w γ : (Fin 2 → S × LieIdx N) → T3) (p : S × LieIdx N → T3) (g : (Fin 2 → S × LieIdx N) → T3) : Prop where
  v3 : Vx X dS V
  v4 : Vx X dS V'
  w2 : Vx X dS w
  g2 : Vx X dS γ
  p1 : Vx X dS fun x : Fin 1 → S × LieIdx N => p (x 0)
  gg : Vx X dS g
  s3 : ∀ (σ : Equiv.Perm (Fin 3)) z, V (fun r => z (σ r)) = V z
  s4 : ∀ (σ : Equiv.Perm (Fin 2 ⊕ Fin 2)) z, V' (fun r => z (σ r)) = V' z
  sg : ∀ a b, g ![a, b] = g ![b, a]

/-- The slots `0, 3 | 1, 2`. -/
@[expose] def eY : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
  Equiv.ofBijective (Sum.elim ![.inl 0, .inr 1] ![.inl 1, .inr 0]) (by decide)

/-- The retained vertex of two slots (B:581). -/
@[expose] def W2r (V : (Fin 3 → S × LieIdx N) → T3) (V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3) (w γ : (Fin 2 → S × LieIdx N) → T3)
    (p : S × LieIdx N → T3) (g : (Fin 2 → S × LieIdx N) → T3) (x : Fin 2 → S × LieIdx N) : T3 :=
  w x + γ x + (1 / 2 : ℝ) • U2 V' g x + (-(1 / 2) : ℝ) • U4 V g x + (-1 : ℝ) • U6 V p g x

/-- The retained vertex of four slots (B:578). -/
@[expose] def F4r (V : (Fin 3 → S × LieIdx N) → T3) (V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3) (g : (Fin 2 → S × LieIdx N) → T3)
    (x : Fin 2 ⊕ Fin 2 → S × LieIdx N) : T3 :=
  V' x + (-1 : ℝ) • (P4 V g x + (P4 V g (fun r => x (eX r)) + P4 V g fun r => x (eY r)))

/-- The graph of the weighted vertex of two slots. -/
@[expose] def wqd (cp : S → Pt ℤ) (ψ : (Fin 2 → S) → ℝ) (W L : (Fin 2 → S × LieIdx N) → T3) : T3 :=
  cs cp (0 : Fin 2) fun x => ψ (fun r => (x r).1) • (W x * L x)

/-- The matter part of `𝒱_R`. -/
@[expose] def mat (cp : S → Pt ℤ) (V : (Fin 3 → S × LieIdx N) → T3) (V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3) (w γ : (Fin 2 → S × LieIdx N) → T3)
    (p : S × LieIdx N → T3) (g : (Fin 2 → S × LieIdx N) → T3) (ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ) (ψ₂ : (Fin 2 → S) → ℝ)
    (r : (Fin 2 → S × LieIdx N) → T3) : T3 :=
  (1 / 2 : ℝ) • qd cp w (fun x => r x + g x) + (1 / 2 : ℝ) • wqd cp ψ₂ γ (fun x => r x + g x) +
    (1 / 8 : ℝ) • qua cp V' (fun x => r x + g x) (fun x => r x + g x) + (-(1 / 12) : ℝ) • cub cp V ψ (fun _ => fun x => r x + g x) +
    (-(1 / 2) : ℝ) • pai cp g (fun i => p i + (1 / 2 : ℝ) • tad V r i) (fun i => p i + (1 / 2 : ℝ) • tad V r i)

/-- The gapped part. -/
@[expose] def gap (cp : S → Pt ℤ) (V : (Fin 3 → S × LieIdx N) → T3) (V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3) (w γ : (Fin 2 → S × LieIdx N) → T3)
    (p : S × LieIdx N → T3) (g : (Fin 2 → S × LieIdx N) → T3) : T3 :=
  (1 / 2 : ℝ) • qd cp w g + (1 / 2 : ℝ) • qd cp γ g + (1 / 8 : ℝ) • qua cp V' g g + (-(1 / 12) : ℝ) • cub cp V (fun _ => 1) ![g, g, g] +
    (-(1 / 2) : ℝ) • pai cp g p p

/-- The error: every term has a gapped line (or the vertex `γ`) and the weight minus one. -/
@[expose] def err (cp : S → Pt ℤ) (V : (Fin 3 → S × LieIdx N) → T3) (γ g : (Fin 2 → S × LieIdx N) → T3) (ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ)
    (ψ₂ : (Fin 2 → S) → ℝ) (r : (Fin 2 → S × LieIdx N) → T3) : T3 :=
  (1 / 2 : ℝ) • wqd cp (fun s => ψ₂ s - 1) γ (fun x => r x + g x) + (-(1 / 4) : ℝ) • cub cp V (fun s => ψ s - 1) ![g, r, r] +
    (-(1 / 4) : ℝ) • cub cp V (fun s => ψ s - 1) ![g, r, g] + (-(1 / 12) : ℝ) • cub cp V (fun s => ψ s - 1) ![g, g, g]

variable {V : (Fin 3 → S × LieIdx N) → T3} {V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3} {w γ : (Fin 2 → S × LieIdx N) → T3}
  {p : S × LieIdx N → T3} {g r : (Fin 2 → S × LieIdx N) → T3} {ψ : (Fin 3 ⊕ Fin 3 → S) → ℝ} {ψ₂ : (Fin 2 → S) → ℝ}

theorem F4r_vx (hS : StOk N dS cp) (h : GOk X dS V V' w γ p g) : Vx X dS (F4r V V' g) := by
  have hP := P4_vx hS h.v3 h.gg
  exact h.v4.add ((hP.add ((hP.equiv eX).add (hP.equiv eY))).const (-1))

theorem W2r_vx (hS : StOk N dS cp) (h : GOk X dS V V' w γ p g) : Vx X dS (W2r V V' w γ p g) :=
  (((h.w2.add h.g2).add ((U2_vx hS h.v4 h.gg).const _)).add ((U4_vx hS h.v3 h.gg).const _)).add ((U6_vx hS h.v3 h.gg h.p1).const _)

/-- Linearity of the graph of two slots in the vertex. -/
theorem qd_add (hS : StOk N dS cp) {W W' L : (Fin 2 → S × LieIdx N) → T3} (h : Vx X dS W) (h' : Vx X dS W') (hL : Tp X dS L) :
    qd cp (fun x => W x + W' x) L = qd cp W L + qd cp W' L := by
  unfold qd
  rw [← (Dn.of h hL).cs_add hS (Dn.of h' hL)]
  exact cs_congr fun x _ => add_mul _ _ _

theorem qd_const (hS : StOk N dS cp) {W L : (Fin 2 → S × LieIdx N) → T3} (h : Vx X dS W) (hL : Tp X dS L) (a : ℝ) :
    qd cp (fun x => a • W x) L = a • qd cp W L := by
  unfold qd
  rw [← (Dn.of h hL).cs_const hS]
  exact cs_congr fun x _ => smT _ _ _

theorem qd_line (hS : StOk N dS cp) {W L L' : (Fin 2 → S × LieIdx N) → T3} (h : Vx X dS W) (hL : Tp X dS L) (hL' : Tp X dS L') :
    qd cp W (fun x => L x + L' x) = qd cp W L + qd cp W L' := by
  unfold qd
  rw [← (Dn.of h hL).cs_add hS (Dn.of h hL')]
  exact cs_congr fun x _ => mul_add _ _ _

theorem qua_add (hS : StOk N dS cp) {W W' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3} {L L' : (Fin 2 → S × LieIdx N) → T3} (h : Vx X dS W)
    (h' : Vx X dS W') (hL : Tp X dS L) (hL' : Tp X dS L') : qua cp (fun x => W x + W' x) L L' = qua cp W L L' + qua cp W' L L' := by
  unfold qua
  rw [← (Dn.of h (hL.mul hL')).cs_add hS (Dn.of h' (hL.mul hL'))]
  exact cs_congr fun x _ => add_mul _ _ _

theorem qua_const (hS : StOk N dS cp) {W : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3} {L L' : (Fin 2 → S × LieIdx N) → T3} (h : Vx X dS W)
    (hL : Tp X dS L) (hL' : Tp X dS L') (a : ℝ) : qua cp (fun x => a • W x) L L' = a • qua cp W L L' := by
  unfold qua
  rw [← (Dn.of h (hL.mul hL')).cs_const hS]
  exact cs_congr fun x _ => smT _ _ _

/-- The quartic graph with the line `r + g`. -/
theorem qua_split (hS : StOk N dS cp) (hV : Vx X dS V') (s4 : ∀ (σ : Equiv.Perm (Fin 2 ⊕ Fin 2)) z, V' (fun r => z (σ r)) = V' z) (hg : Tp X dS g)
    (hr : Tp X dS r) : qua cp V' (fun x => r x + g x) (fun x => r x + g x) = qua cp V' r r + (2 : ℝ) • qua cp V' r g + qua cp V' g g := by
  have a1 := Dn.of hV (hr.mul hr)
  have a2 := Dn.of hV (hr.mul hg)
  have a3 := Dn.of hV (hg.mul hr)
  have a4 := Dn.of hV (hg.mul hg)
  have e1 : qua cp V' g r = qua cp V' r g := by
    unfold qua
    rw [← a2.relabel hS (Equiv.sumComm (Fin 2) (Fin 2)) (.inl 0) (.inl 0)]
    refine cs_congr fun z _ => ?_
    rw [s4 (Equiv.sumComm (Fin 2) (Fin 2)) z]
    exact congrArg _ (mul_comm _ _)
  have e : qua cp V' (fun x => r x + g x) (fun x => r x + g x) = (qua cp V' r r + qua cp V' r g) + (qua cp V' g r + qua cp V' g g) := by
    unfold qua
    rw [← a1.cs_add hS a2, ← a3.cs_add hS a4, ← (a1.add a2).cs_add hS (a3.add a4)]
    exact cs_congr fun z _ => by ring
  rw [e, e1]; module

/-- The cubic graph with one gapped line, as a quartic graph with the crossed pairings. -/
theorem cub_cross (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (hr : Tp X dS r) (sr : ∀ a b, r ![a, b] = r ![b, a]) :
    cub cp V (fun _ => 1) ![g, r, r] = qua cp (fun x => P4 V g fun i => x (eX i)) r r ∧
      cub cp V (fun _ => 1) ![g, r, r] = qua cp (fun x => P4 V g fun i => x (eY i)) r r := by
  have hP := P4_vx hS hV hg
  constructor
  · rw [cub_one hS hV hg hr hr, ← (Dn.of hP (cross_tp hr hr)).relabel hS eX (.inl 0) (.inl 0)]
    refine cs_congr fun z _ => congrArg _ (congrArg₂ (· * ·) (congrArg r ?_) (congrArg r ?_)) <;> funext i <;> fin_cases i <;> rfl
  · rw [cub_one hS hV hg hr hr, ← (Dn.of hP (cross_tp hr hr)).relabel hS eY (.inl 0) (.inl 0)]
    refine cs_congr fun z _ => congrArg _ (congrArg₂ (· * ·) (congrArg r ?_) ?_)
    · funext i; fin_cases i <;> rfl
    · rw [sr]; refine congrArg r ?_; funext i; fin_cases i <;> rfl

/-- The weight minus one, when the first line is gapped. -/
theorem cub_weight (hS : StOk N dS cp) (hV : Vx X dS V) {L : Fin 3 → (Fin 2 → S × LieIdx N) → T3} (hL : ∀ i, Tp X dS (L i)) (hg : Vx X dS (L 0))
    (hψ : CutOk dS ψ) : cub cp V ψ L = cub cp V (fun _ => 1) L + cub cp V (fun s => ψ s - 1) L := by
  have h0 := cub_dn_g hV hL hg
  have hs : ∀ z : Fin 3 ⊕ Fin 3 → S × LieIdx N, |ψ (fun r => (z r).1) - 1| ≤ 2 * wg dS z ^ 0 := fun z => by
    have := hψ.le fun r => (z r).1
    rw [abs_le] at this ⊢
    constructor <;> simp <;> linarith
  have h1 := h0.smul (w := fun s => ψ s - 1) (fun u s => by rw [hψ.inv]) zero_le_two hs
  unfold cub
  rw [← (h0.const 1).cs_add hS h1]
  exact cs_congr fun z _ => by module

theorem wqd_weight (hS : StOk N dS cp) {W L : (Fin 2 → S × LieIdx N) → T3} (hW : Vx X dS W) (hL : Tp X dS L)
    (hi : ∀ u s, ψ₂ (fun r => dS.shift u (s r)) = ψ₂ s) (hb : ∀ s, |ψ₂ s| ≤ 1) : wqd cp ψ₂ W L = qd cp W L + wqd cp (fun s => ψ₂ s - 1) W L := by
  have h0 := Dn.of hW hL
  have hs : ∀ z : Fin 2 → S × LieIdx N, |ψ₂ (fun r => (z r).1) - 1| ≤ 2 * wg dS z ^ 0 := fun z => by
    have := hb fun r => (z r).1
    rw [abs_le] at this ⊢
    constructor <;> simp <;> linarith
  have h1 := h0.smul (w := fun s => ψ₂ s - 1) (fun u s => by rw [hi]) zero_le_two hs
  unfold wqd qd
  rw [← h0.cs_add hS h1]
  exact cs_congr fun z _ => by module

/-- The pairing of the tadpoles, split. -/
theorem pai_split (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (sg : ∀ a b, g ![a, b] = g ![b, a])
    (hp : Vx X dS fun x : Fin 1 → S × LieIdx N => p (x 0)) (hr : Tp X dS r) :
    pai cp g (fun i => p i + (1 / 2 : ℝ) • tad V r i) (fun i => p i + (1 / 2 : ℝ) • tad V r i) =
      pai cp g p p + qd cp (U6 V p g) r + (1 / 4 : ℝ) • qua cp (P4 V g) r r := by
  have ht := (tad_fold hS hV hr).2
  have b1 := pai_dn hp hp hg
  have b2 := pai_dn hp ht hg
  have b3 := pai_dn ht hp hg
  have b4 := pai_dn ht ht hg
  rw [← pai_one hS hV hg hp hr, ← pai_two hS hV hg hr]
  have e1 : pai cp g (tad V r) p = pai cp g p (tad V r) := by
    unfold pai
    rw [← b2.relabel hS (Equiv.swap (0 : Fin 2) 1) 0 0]
    refine cs_congr fun z _ => ?_
    have : g (fun i => z (Equiv.swap (0 : Fin 2) 1 i)) = g z := by
      rw [← vec2 (fun i => z (Equiv.swap (0 : Fin 2) 1 i)), ← vec2 z]; exact (sg _ _).symm
    rw [this]
    show _ = p (z (Equiv.swap (0 : Fin 2) 1 0)) * g z * tad V r (z (Equiv.swap (0 : Fin 2) 1 1))
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  have e : pai cp g (fun i => p i + (1 / 2 : ℝ) • tad V r i) (fun i => p i + (1 / 2 : ℝ) • tad V r i) =
      (pai cp g p p + (1 / 2 : ℝ) • pai cp g p (tad V r)) + ((1 / 2 : ℝ) • pai cp g (tad V r) p + (1 / 4 : ℝ) • pai cp g (tad V r) (tad V r)) := by
    unfold pai
    rw [← b2.cs_const hS, ← b3.cs_const hS, ← b4.cs_const hS, ← b1.cs_add hS (b2.const _), ← (b3.const _).cs_add hS (b4.const _),
      ← (b1.add (b2.const _)).cs_add hS ((b3.const _).add (b4.const _))]
    refine cs_congr fun z _ => ?_
    simp only [add_mul, mul_add, smT, mTs]
    module
  rw [e, e1]; module

/-- **The splitting of the matter part.** -/
theorem mat_split (hS : StOk N dS cp) (h : GOk X dS V V' w γ p g) (hr : Tp X dS r) (sr : ∀ a b, r ![a, b] = r ![b, a]) (hψ : CutOk dS ψ)
    (hi : ∀ u s, ψ₂ (fun r => dS.shift u (s r)) = ψ₂ s) (hb : ∀ s, |ψ₂ s| ≤ 1) :
    mat cp V V' w γ p g ψ ψ₂ r = gap cp V V' w γ p g + ((1 / 2 : ℝ) • qd cp (W2r V V' w γ p g) r + (1 / 8 : ℝ) • qua cp (F4r V V' g) r r +
      (-(1 / 12) : ℝ) • cub cp V ψ ![r, r, r]) + err cp V γ g ψ ψ₂ r := by
  have hgt := h.gg.tp
  have hP := P4_vx hS h.v3 h.gg
  have t1 : ∀ i, Tp X dS ((![g, r, r] : Fin 3 → (Fin 2 → S × LieIdx N) → T3) i) := fun i => by fin_cases i <;> assumption
  have t2 : ∀ i, Tp X dS ((![g, r, g] : Fin 3 → (Fin 2 → S × LieIdx N) → T3) i) := fun i => by fin_cases i <;> assumption
  have t3 : ∀ i, Tp X dS ((![g, g, g] : Fin 3 → (Fin 2 → S × LieIdx N) → T3) i) := fun i => by fin_cases i <;> assumption
  unfold mat gap err
  rw [qd_line hS h.w2 hr hgt, wqd_weight hS h.g2 (hr.add hgt) hi hb, qd_line hS h.g2 hr hgt, qua_split hS h.v4 h.s4 hgt hr,
    cub_split hS h.v3 h.s3 h.gg hr hψ, pai_split hS h.v3 h.gg h.sg h.p1 hr, cub_weight hS h.v3 t1 h.gg hψ, cub_weight hS h.v3 t2 h.gg hψ,
    cub_weight hS h.v3 t3 h.gg hψ, qua_one hS h.v4 h.gg hr, cub_two hS h.v3 h.gg hr]
  have u2 := U2_vx hS h.v4 h.gg
  have u4 := U4_vx hS h.v3 h.gg
  have u6 := U6_vx hS h.v3 h.gg h.p1
  have e2 : qd cp (W2r V V' w γ p g) r = qd cp w r + qd cp γ r + (1 / 2 : ℝ) • qd cp (U2 V' g) r + (-(1 / 2) : ℝ) • qd cp (U4 V g) r +
      (-1 : ℝ) • qd cp (U6 V p g) r := by
    rw [← qd_const hS u2 hr, ← qd_const hS u4 hr, ← qd_const hS u6 hr, ← qd_add hS h.w2 h.g2 hr, ← qd_add hS (h.w2.add h.g2) (u2.const _) hr,
      ← qd_add hS ((h.w2.add h.g2).add (u2.const _)) (u4.const _) hr, ← qd_add hS (((h.w2.add h.g2).add (u2.const _)).add (u4.const _)) (u6.const _) hr]
    rfl
  have e4 : qua cp (F4r V V' g) r r = qua cp V' r r + (-1 : ℝ) • (qua cp (P4 V g) r r +
      (qua cp (fun x => P4 V g fun i => x (eX i)) r r + qua cp (fun x => P4 V g fun i => x (eY i)) r r)) := by
    rw [← qua_add hS (hP.equiv eX) (hP.equiv eY) hr hr, ← qua_add hS hP ((hP.equiv eX).add (hP.equiv eY)) hr hr,
      ← qua_const hS (hP.add ((hP.equiv eX).add (hP.equiv eY))) hr hr, ← qua_add hS h.v4 ((hP.add ((hP.equiv eX).add (hP.equiv eY))).const _) hr hr]
    rfl
  obtain ⟨c1, c2⟩ := cub_cross hS h.v3 h.gg hr sr
  rw [e2, e4, ← c1, ← c2]
  module

end YMFlow.M3.Proofs.Ends

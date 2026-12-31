module

public import YMFlow.M3.Proofs.Compare.Id1
public import YMFlow.Lib.Ward.PK4

/-!
# l.compare: the tadpole as a vector over the slots

`tadV`: the tadpole `𝔭` of a pair on the joint space, zero at the points. It is covariant and of polynomial growth
(`vok_tadpole_joint`), vanishes off the fine links (`tadpole_joint_coarse`), and `𝒟∘*𝔭 = 0` (l.ward (e.ward), the first
of `WardIds`), `Ĩ*𝔭 = 0` (`tadpole_joint_ker`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- Sums over the slots of a function which vanishes off the image of an injection of the sites. -/
theorem tsum_img {S : Type} {j : S → JSite} (hj : Function.Injective j) {f : JSlot N → T3}
    (hf : ∀ y : JSlot N, (¬∃ s, j s = y.1) → f y = 0) :
    ∑' y, f y = ∑' p : S × LieIdx N, f (j p.1, p.2) := by
  refine (Function.Injective.tsum_eq (g := fun p : S × LieIdx N => ((j p.1, p.2) : JSlot N))
    (fun p q h => Prod.ext (hj (Prod.mk.inj h).1) (Prod.mk.inj h).2) fun y hy => ?_).symm
  by_contra h
  refine hy (hf y fun ⟨s, hs⟩ => h ⟨(s, y.2), ?_⟩)
  exact Prod.ext hs rfl

theorem coefProd_snd_zero {f g : Fin 3 → ℝ} (hg : ∀ m, g m = 0) (n : Fin 3) : coefProd ![f, g] n = 0 := by
  rw [T3.coefProd_two, show T3.mk g = 0 from funext hg, mul_zero]
  rfl

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (G : TKer N JLink JLink) (Nk : TKer N (Pt ℤ) JLink)

/-- The tadpole as a function of one slot (zero at the points). -/
@[expose] def tadE : (Fin 1 → JSlot N) → T3 :=
  extS (T := JSite) Sum.inl fun cfg : Fin 1 → JLab N =>
    T3.mk fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (cfg 0) n

/-- The tadpole as a vector over the slots. -/
abbrev tadV : Vx N := vv (tadE K X W0 W1 H G Nk)

theorem tadV_inl (l : JLink) (α : LieIdx N) :
    tadV K X W0 W1 H G Nk (Sum.inl l, α) = T3.mk fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (l, α) n :=
  extS_apply Sum.inl_injective _ (fun _ => l) (fun _ => α)

theorem tadV_inr (p : Pt ℤ) (α : LieIdx N) : tadV K X W0 W1 H G Nk (Sum.inr p, α) = 0 :=
  extS_off _ fun ⟨s, hs⟩ => by have := hs 0; cases this

variable {K X W0 W1 H G Nk}
variable (hG : G.CommMagnetic X (jointLinkSites K.b) (jointLinkSites K.b)) (hGc : G.CommColourX X)
  (hGp : G.PolyGrowth (jointLinkSites K.b) (jointLinkSites K.b)) (hN : Nk.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b))
  (hNc : Nk.CommColourX X) (hNp : Nk.PolyGrowth (finePtSites K.b) (jointLinkSites K.b))

include hG hGc hGp hN hNc hNp

theorem vok_tadE : VOk X (jointSiteSites K.b) fun _ : Unit => tadE K X W0 W1 H G Nk :=
  (vok_tadpole_joint K X W0 W1 H hG hGc hGp hN hNc hNp).ext (sok_jointSite (YMFlow.Lib.Misc.K_b_pos K))
    Sum.inl_injective (fun _ => rfl) (fun _ _ => rfl)

theorem cv1_tadV : Cv1 X K.b (tadV K X W0 W1 H G Nk) := cv1_vv (vok_tadE hG hGc hGp hN hNc hNp)

theorem vg_tadV : Vg (wJ K.b) (tadV K X W0 W1 H G Nk) :=
  vg_vv (YMFlow.Lib.Misc.K_b_pos K) (vok_tadE hG hGc hGp hN hNc hNp)

/-- The tadpole vanishes off the fine links. -/
theorem tadV_off (hGi : G.CommInversion (jointLinkSites K.b) (jointLinkSites K.b))
    (hNi : Nk.CommInversion (finePtSites K.b) (jointLinkSites K.b)) (x : JSlot N) (hx : ¬∃ e, jf e = x.1) :
    tadV K X W0 W1 H G Nk x = 0 := by
  obtain ⟨(e | f) | p, α⟩ := x
  · exact absurd ⟨e, rfl⟩ hx
  · rw [tadV_inl]
    funext n
    exact tadpole_joint_coarse K X W0 W1 H hG hGc hGp hN hNc hNp hGi hNi f α n
  · exact tadV_inr K X W0 W1 H G Nk p α

omit hG hGc hGp hN hNc hNp in
/-- The action of the transpose of a kernel into the gauge slots vanishes on the link slots. -/
theorem av_tp_off {S S' : Type} {j : S → JSite} {j' : S' → JSite} (F : TKer N S S') (u : Vx N) (x : JSlot N)
    (hx : ¬∃ s, j' s = x.1) : av (tp (emb j j' F)) u x = 0 := by
  unfold av tp
  refine (tsum_congr fun y => ?_).trans tsum_zero
  rw [emb_off_r _ _ hx, zero_mul]

/-- **`𝒟∘*𝔭 = 0`**: (e.ward) at the internal points, the column of `𝒟∘` at the points of `bℤ⁴` being zero. -/
theorem tadV_D (hGi : G.CommInversion (jointLinkSites K.b) (jointLinkSites K.b))
    (hNi : Nk.CommInversion (finePtSites K.b) (jointLinkSites K.b))
    (hw : ∀ (φ : GLab N) (n : Fin 3), ∑' i : JLab N, coefProd ![(jointSpace K W0 X W1 H).dV 0 ![] i φ,
      fun m => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab i m] n = 0) :
    av (tp (emb jf jp (fineD K.b X))) (tadV K X W0 W1 H G Nk) = fun _ => 0 := by
  classical
  have hb := YMFlow.Lib.Misc.K_b_pos K
  funext x
  obtain ⟨xs, β⟩ := x
  rcases xs with l | p
  · exact av_tp_off _ _ _ fun ⟨s, hs⟩ => by cases hs
  have sm := sm_row hb (ed_fineD K X).tp (vg_tadV (W0 := W0) (W1 := W1) (H := H) hG hGc hGp hN hNc hNp) (Sum.inr p, β)
  have e1 : av (tp (emb jf jp (fineD K.b X))) (tadV K X W0 W1 H G Nk) (Sum.inr p, β) =
      ∑' q : Link ℤ × LieIdx N, tl (fineD K.b X).lab q (p, β) *
        T3.mk fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (Sum.inl q.1, q.2) n := by
    unfold av tp
    rw [tsum_img jf_inj fun y hy => by rw [emb_off_l _ hy, zero_mul]]
    refine tsum_congr fun q => ?_
    rw [emb_at jf_inj jp_inj, tadV_inl]
  have sm' : Sm fun q : Link ℤ × LieIdx N => tl (fineD K.b X).lab q (p, β) *
      T3.mk fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (Sum.inl q.1, q.2) n := by
    have := sm.comp_inj (g := fun q : Link ℤ × LieIdx N => ((jf q.1, q.2) : JSlot N))
      (fun q q' h => Prod.ext (jf_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    unfold Sm at this ⊢
    refine this.congr fun q => congrArg n3 ?_
    simp only [tp]
    rw [emb_at jf_inj jp_inj, tadV_inl]
  rw [e1]
  by_cases hc : InCoarseZ K.b p
  · refine (tsum_congr fun q => ?_).trans tsum_zero
    have : tl (fineD (N := N) K.b X).lab q (p, β) = 0 := by funext n; simp [tl, TKer.lab, fineD, hc]
    rw [this, zero_mul]
  funext n
  rw [T3.tsum_apply sm'.summable]
  have hw' := hw (p, β) n
  rw [← Function.Injective.tsum_eq (g := fun q : Link ℤ × LieIdx N => ((Sum.inl q.1, q.2) : JLab N))
    (fun q q' h => Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2) ?_] at hw'
  · refine Eq.trans (tsum_congr fun q => ?_) hw'
    rw [T3.coefProd_two]
    refine congrArg (fun a : T3 => (a * _) n) ?_
    funext m
    simp only [tl, TKer.lab, fineD, jointSpace, if_neg hc, jointDker_eq]
    rfl
  · intro i hi
    obtain ⟨(e | f), α⟩ := i
    · exact ⟨(e, α), rfl⟩
    · exact absurd (coefProd_snd_zero (fun m : Fin 3 => tadpole_joint_coarse K X W0 W1 H hG hGc hGp hN hNc hNp hGi hNi f α m) n) hi

end YMFlow.M3.Proofs.Compare

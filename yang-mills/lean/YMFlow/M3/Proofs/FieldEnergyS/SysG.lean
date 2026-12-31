module

public import YMFlow.M3.Proofs.FieldEnergyS.Target
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.M3.Proofs.FieldEnergyS.Sites
public import YMFlow.Lib.Critical.RY2

/-!
# l.fieldenergy, Part B: the label systems

Along tori whose sides `L m` tend to infinity: the field labels (`fSys`), the gauge labels (`gSys`) and the components of
the target of a gauge condition (`tSys`, for sides which are multiples of `b`), with their centred lifts.
-/

@[expose] public section

noncomputable section

open Filter Topology
open YMFlow.Lib.Torus (lft proj_lft lft_proj)

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {L : ℕ → ℕ+}

/-- The gauge labels. -/
def gSys (N : ℕ) (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) : YMFlow.Lib.Critical.Sys L (GLab N) fun m => GLabT (L m) N where
  pr m i := (proj (L m) i.1, i.2)
  lf m j := (lft j.1, j.2)
  pr_lf m j := by simp [proj_lft]
  lf_ev i := by
    filter_upwards [YMFlow.Lib.Critical.lft_proj_ev hL i.1] with m hm
    simp [hm]
  pos i := i.1
  posT m j := j.1
  posT_pr m i := rfl
  lf_pos m j := YMFlow.Lib.Critical.pdist_lft _
  sm a ha := by
    have h := (YMFlow.Lib.Ward.summable_exp_pdist ha 0).mul_of_nonneg
      (Summable.of_finite (f := fun _ : LieIdx N => (1 : ℝ))) (fun _ => (Real.exp_pos _).le) fun _ => zero_le_one
    simpa using h

section TargetSys

variable {T : Type} {TT : ℕ+ → Type}

/-- The part of `IsGaugeCond` on the labels of the target. -/
def TgOK (b : ℕ) (G : GaugeCond N T TT) (L : ℕ → ℕ+) : Prop :=
  0 < b ∧ G.tgZ.IsRepOn (InCoarseZ b) (InCellB b) ∧ (∀ m, b ∣ (L m : ℕ)) ∧ ∀ m,
    (∀ τ, (G.tgT (L m)).site (G.tproj (L m) τ) = proj (L m) (G.tgZ.site τ)) ∧
      (∀ τ, (G.tgT (L m)).comp (G.tproj (L m) τ) ↔ G.tgZ.comp τ) ∧
      Function.Surjective (G.tproj (L m)) ∧
      ∀ τ τ', G.tproj (L m) τ = G.tproj (L m) τ' ↔ ∃ v : Pt ℤ, (∀ k, ((L m : ℕ) : ℤ) ∣ v k) ∧ τ' = G.tgZ.shift v τ

theorem TgOK.of {b : ℕ} (hb : 0 < b) {G : GaugeCond N T TT} (hG : IsGaugeCond b G) (hL : ∀ m, b ∣ (L m : ℕ)) :
    TgOK b G L := by
  obtain ⟨δ, c, -, -, C, hr, -, hT, -⟩ := hG
  exact ⟨hb, hr, hL, fun m => ⟨(hT _ (hL m)).2.2.1, (hT _ (hL m)).2.2.2.1, (hT _ (hL m)).2.2.2.2.1,
    (hT _ (hL m)).2.2.2.2.2⟩⟩

variable {b : ℕ} {G : GaugeCond N T TT}

/-- The centred lift of a component of the target. -/
theorem TgOK.exists_lift (h : TgOK b G L) (m : ℕ) (j : {τ : TT (L m) // (G.tgT (L m)).comp τ}) :
    ∃ i : {τ : T // G.tgZ.comp τ}, G.tproj (L m) i.1 = j.1 ∧ G.tgZ.site i.1 = lft ((G.tgT (L m)).site j.1) := by
  obtain ⟨hb, hr, hd, h⟩ := h
  obtain ⟨hs, hc, hsur, hiff⟩ := h m
  obtain ⟨-, -, -, -, -, -, hst, hct, -⟩ := hr
  obtain ⟨τ, hτ⟩ := hsur j.1
  set v : Pt ℤ := lft ((G.tgT (L m)).site j.1) - G.tgZ.site τ
  have hv : ∀ k, ((L m : ℕ) : ℤ) ∣ v k := fun k => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := congrFun (proj_lft ((G.tgT (L m)).site j.1)) k
    have h2 := congrFun (hs τ) k
    rw [hτ] at h2
    simp only [proj] at h1 h2
    simp only [v, Pi.sub_apply, Int.cast_sub]
    rw [h1, h2, sub_self]
  have hvc : InCoarseZ b v := fun k => (by exact_mod_cast hd m : (b : ℤ) ∣ ((L m : ℕ) : ℤ)).trans (hv k)
  refine ⟨⟨G.tgZ.shift v τ, (hct v hvc τ).2 ((hc τ).1 (by rw [hτ]; exact j.2))⟩, ?_, ?_⟩
  · exact ((hiff τ _).2 ⟨v, hv, rfl⟩).symm.trans hτ
  · show G.tgZ.site (G.tgZ.shift v τ) = _
    rw [hst v hvc]; simp [v]

/-- The components of the target. -/
def tSys (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (h : TgOK b G L) :
    YMFlow.Lib.Critical.Sys L {τ : T // G.tgZ.comp τ} fun m => {τ : TT (L m) // (G.tgT (L m)).comp τ} where
  pr m i := ⟨G.tproj (L m) i.1, ((h.2.2.2 m).2.1 i.1).2 i.2⟩
  lf m j := (h.exists_lift m j).choose
  pr_lf m j := Subtype.ext (h.exists_lift m j).choose_spec.1
  lf_ev i := by
    filter_upwards [YMFlow.Lib.Critical.lft_proj_ev hL (G.tgZ.site i.1)] with m hm
    set j : {τ : TT (L m) // (G.tgT (L m)).comp τ} := ⟨G.tproj (L m) i.1, ((h.2.2.2 m).2.1 i.1).2 i.2⟩
    have h1 := (h.exists_lift m j).choose_spec
    set i' := (h.exists_lift m j).choose
    have hd := h.2.2.1
    obtain ⟨hs, hc, hsur, hiff⟩ := h.2.2.2 m
    obtain ⟨-, -, -, h0, -, -, hst, -⟩ := h.2.1
    obtain ⟨v, hv, hv'⟩ := (hiff i.1 i'.1).1 h1.1.symm
    have hvc : InCoarseZ b v := fun k => (by exact_mod_cast hd m : (b : ℤ) ∣ ((L m : ℕ) : ℤ)).trans (hv k)
    have h2 := h1.2
    rw [hv', hst v hvc, show (G.tgT (L m)).site j.1 = proj (L m) (G.tgZ.site i.1) from hs i.1, hm] at h2
    have hv0 : v = 0 := by simpa using h2
    exact Subtype.ext (by rw [hv', hv0, h0])
  pos i := G.tgZ.site i.1
  posT m j := (G.tgT (L m)).site j.1
  posT_pr m i := (h.2.2.2 m).1 i.1
  lf_pos m j := by rw [(h.exists_lift m j).choose_spec.2, YMFlow.Lib.Critical.pdist_lft]
  sm a ha := by
    obtain ⟨M, hM⟩ := summable_target h.1 h.2.1
    have h1 := (hM (fun x => Real.exp (-(a * (pdist x 0 : ℝ)))) (YMFlow.Lib.Ward.summable_exp_pdist ha 0)
      fun _ => (Real.exp_pos _).le).1
    refine (h1.comp_injective (i := fun i : {τ : T // G.tgZ.comp τ} => i.1) Subtype.val_injective).congr fun i => ?_
    simp [i.2]

/-- The components of the target on a torus are finitely many. -/
theorem TgOK.finite (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (h : TgOK b G L) (m : ℕ) :
    Finite {τ : TT (L m) // (G.tgT (L m)).comp τ} := by
  set S := tSys hL h
  set r : ℝ := ((L m : ℕ) : ℝ)
  have hs := S.sm 1 one_pos
  have hfin : {i | Real.exp (-r) ≤ Real.exp (-(1 * (pdist (S.pos i) 0 : ℝ)))}.Finite := by
    have h1 := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-r)))
    refine (Filter.eventually_cofinite.1 h1).subset fun i hi => ?_
    simpa using hi
  haveI := hfin.to_subtype
  have hle : ∀ j, Real.exp (-r) ≤ Real.exp (-(1 * (pdist (S.pos (S.lf m j)) 0 : ℝ))) := fun j => by
    rw [S.nT_lf, Real.exp_le_exp]
    have : pdist (S.posT m j) 0 ≤ (L m : ℕ) := by
      refine Finset.sup_le fun k _ => ?_
      have h2 := ZMod.natAbs_valMinAbs_le ((S.posT m j - 0) k : ZMod (L m : ℕ))
      exact h2.trans (Nat.div_le_self _ _)
    have h3 : S.nT m j ≤ r := by
      show ((pdist (S.posT m j) 0 : ℕ) : ℝ) ≤ ((L m : ℕ) : ℝ)
      exact Nat.cast_le.2 this
    linarith
  refine Finite.of_injective (β := {i | Real.exp (-r) ≤ Real.exp (-(1 * (pdist (S.pos i) 0 : ℝ)))})
    (fun j => ⟨S.lf m j, hle j⟩) fun j j' hj => S.lf_inj m ?_
  simpa using congrArg Subtype.val hj

end TargetSys

end YMFlow.M3.Proofs.FieldEnergyS

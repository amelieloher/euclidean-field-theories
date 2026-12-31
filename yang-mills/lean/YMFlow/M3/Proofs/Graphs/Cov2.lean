module

public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Critical.Critical10
public import YMFlow.M3.Proofs.Graphs.Cov

/-!
# x.graphs, stage 4j: the pair of (e.graphs) is a pair for the coarse translations

The inversion (`sy_inv`) and the conclusion (`pair_on`): `IsPairOn` for the pair of (e.graphs), from `𝒦𝒟 = 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-! ## The inversion -/

/-- The scalar block. -/
def sR (N : ℕ) (σ : T3) : Matrix (LieIdx N) (LieIdx N) T3 := Matrix.of fun a b => if a = b then σ else 0

/-- The inversion with the sign `σ = ±1` is orthogonal. -/
theorem ort_inv {S : Type} {dS : SiteData S} (hw : IsWt (wS (N := N) dS)) (hb : Function.Bijective dS.inv)
    (hp : ∀ s, dS.pos (dS.inv s) = -dS.pos s) {σ : T3} (hσ : σ * σ = 1) :
    Ort (wS dS) (Um dS.inv fun _ => sR N σ) (Us dS.inv) := by
  have w : ∀ s (a b : LieIdx N), wS dS (dS.inv s, a) = wS dS (s, b) := fun s a b => by
    show 1 + enorm4 _ = 1 + enorm4 _
    rw [hp, YMFlow.Lib.Taylor.enorm4_neg]
  have n0 := n3_nonneg σ
  refine Um_ort (C := 1 + n3 σ) (m := 0) hb (fun s => ?_) hw (by linarith) (fun s a b => ?_) (fun s a b => ?_) fun s a b => ?_
  · funext a b
    rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single a (fun c _ hc => ?_) fun h => absurd (Finset.mem_univ a) h).trans ?_
    · show (if c = a then σ else 0) * _ = 0
      rw [if_neg hc, zero_mul]
    · show (if a = a then σ else 0) * (if a = b then σ else 0) = (1 : Matrix (LieIdx N) (LieIdx N) T3) a b
      rw [if_pos rfl, Matrix.one_apply]
      by_cases h : a = b
      · rw [if_pos h, if_pos h, hσ]
      · rw [if_neg h, if_neg h, mul_zero]
  · rw [w s a b]; nlinarith [wS_one_le dS (s, b)]
  · rw [w s a b]; nlinarith [wS_one_le dS (s, b)]
  · rw [pow_zero, mul_one]
    show n3 (if a = b then σ else 0) ≤ _
    split_ifs
    · linarith
    · rw [n3_zero]; linarith

/-- The product with a scalar block. -/
theorem blk_scal (B : Matrix (LieIdx N) (LieIdx N) T3) (σ : T3) (α β : LieIdx N) :
    (B * sR N σ) α β = B α β * σ ∧
      (sR N σ * B) α β = σ * B α β := by
  constructor
  · rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single β (fun c _ hc => ?_) fun h => absurd (Finset.mem_univ β) h).trans ?_
    · show _ * (if c = β then σ else 0) = 0
      rw [if_neg hc, mul_zero]
    · show _ * (if β = β then σ else 0) = _
      rw [if_pos rfl]
  · rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single α (fun c _ hc => ?_) fun h => absurd (Finset.mem_univ α) h).trans ?_
    · show (if α = c then σ else 0) * _ = 0
      rw [if_neg fun h => hc h.symm, zero_mul]
    · show (if α = α then σ else 0) * _ = _
      rw [if_pos rfl]

theorem link_inv_bij : Function.Bijective linkSites.inv := sInv_link.bij.bijective

theorem pt_inv_bij : Function.Bijective ptSites.inv := (neg_involutive (G := Pt ℤ)).bijective

theorem ort_link : Ort (wS linkSites) (Um linkSites.inv fun _ => sR N (-1))
    (Us linkSites.inv) := ort_inv isWt_link link_inv_bij Lib.Misc.pos_inv_link (by ring)

theorem ort_pt : Ort (wS ptSites) (Um ptSites.inv fun _ => sR N 1)
    (Us ptSites.inv) := ort_inv isWt_pt pt_inv_bij YMFlow.Lib.Misc.pos_inv_pt (by ring)

theorem inCoarseZ_neg {b : ℕ} (x : Pt ℤ) : InCoarseZ b (-x) ↔ InCoarseZ b x := by
  unfold InCoarseZ
  exact forall_congr' fun i => by rw [Pi.neg_apply, dvd_neg]

/-- **The inversion.** -/
theorem sy_inv : Sy K W0 X (mO isWt_link ort_link) (mO isWt_pt ort_pt) := by
  have hd : mD K.b X ≫ mO isWt_pt ort_pt = mO isWt_link ort_link ≫ mD K.b X := by
    refine hom_ext (itw_of_blk (sh := linkSites.inv) (sg := ptSites.inv) (R := fun _ => sR N (-1)) (R' := fun _ => sR N 1)
      (A' := tl (fineD K.b X).lab) (A := tl (fineD K.b X).lab) link_inv_bij fun e x => ?_)
    funext α β
    rw [(blk_scal _ _ α β).1, (blk_scal _ _ α β).2, mul_one, neg_one_mul]
    refine T3.ext fun n => ?_
    show (fineD K.b X) n (linkSites.inv e) (-x) α β = (-(blk (tl (fineD K.b X).lab) e x α β)) n
    have e1 : (-(blk (tl (fineD K.b X).lab) e x α β)) n = -((fineD K.b X) n e x α β) := by
      rw [T3.neg_apply]; rfl
    rw [e1]
    unfold fineD
    by_cases h : InCoarseZ K.b x
    · rw [if_pos h, if_pos ((inCoarseZ_neg x).2 h)]; simp
    · rw [if_neg h, if_neg fun q => h ((inCoarseZ_neg x).1 q), Dker0_inv]; rfl
  refine ⟨hom_ext (itw_of_blk (sh := linkSites.inv) (sg := linkSites.inv) (R := fun _ => sR N (-1)) (R' := fun _ => sR N (-1))
    (A' := eK K W0 X) (A := eK K W0 X) link_inv_bij fun e e' => ?_), hd, dU_of_orth (mO_l _ _) (mO_r _ _) hd,
    J_Um (sh := ptSites.inv) (R := fun _ => sR N 1) rfl fun x => inCoarseZ_neg x⟩
  funext α β
  rw [(blk_scal _ _ α β).1, (blk_scal _ _ α β).2, mul_comm]
  exact congrArg _ (eK_inv K W0 X e e' α β)

/-! ## Back to the kernels -/

variable {K W0 X}

theorem inv_of_itw {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} (hS : Function.Injective dS.inv)
    {F : TKer N S S'} {σ σ' : ℝ} (hs : ∀ s, dS.invSign s = σ) (hs' : ∀ s, dS'.invSign s = σ') (h1 : σ * σ = 1)
    (h : Itw (Um dS.inv fun _ => sR N (σ • 1))
      (Um dS'.inv fun _ => sR N (σ' • 1)) (tl F.lab) (tl F.lab)) :
    F.CommInversion dS dS' := fun n s s' => by
  funext α β
  have q := congrArg (fun a : T3 => a n) (congrFun (congrFun (blk_of_itw hS h s s') α) β)
  simp only [(blk_scal _ _ α β).1, (blk_scal _ _ α β).2] at q
  rw [mul_comm, smul_one_mul_T3, smul_one_mul_T3, T3.smul_apply, T3.smul_apply] at q
  have q' : σ' * F n (dS.inv s) (dS'.inv s') α β = σ * F n s s' α β := q
  show (dS.invSign s * dS'.invSign s') * F n (dS.inv s) (dS'.inv s') α β = _
  rw [hs, hs', mul_assoc, q', ← mul_assoc, h1, one_mul]

variable {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} [Nontrivial (CV N)]

theorem sy_pair (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0) {U : Fw N ⟶ Fw N} {V : Gw N ⟶ Gw N}
    (s : Sy K W0 X U V) : Itw U.m U.m (mG h).m (mG h).m ∧ Itw V.m U.m (mN K X).m (mN K X).m := by
  obtain ⟨h1, h2⟩ := pair_comm (lap K X) (mK_sym K W0 X) (mG_sym h) (D_mG h) (mG_K h hKD) s.k s.d s.du s.j
  exact ⟨congrArg LMat.m h1, congrArg LMat.m h2⟩

/-- **The pair of (e.graphs) is a pair for the translations by `bℤ⁴`.** -/
theorem pair_on (h : IsTreeInv0 K W0 X G0) (hKD : mK K W0 X ≫ mD K.b X = 0) :
    IsPairOn (fineX K.b X) (InCoarseZ K.b) (fineKker K W0 X) (fineD K.b X) (intOne K.b) (tk (mG h).m) (tk (mN K X).m) := by
  obtain ⟨p1, p2, p3, -, p5, p6, p7, -, p9, p10, -⟩ := pair_exists h hKD
  have n4 : NN (intOne K.b) (tk (mN K X).m) := fun p q => by
    rw [← mJ_lab]; exact nn_ll (mJ N K.b) (mN K X) p q
  have col : ∀ {S S' : Type} {F : TKer N S S'}, Itw (Um id fun _ => cR (fineX K.b X)) (Um id fun _ => cR (fineX K.b X))
      (tl F.lab) (tl F.lab) → F.CommColourX (fineX K.b X) := fun {S S' F} hF n s s' =>
    ((cR_blk (A := tl F.lab) _ s s').1 (blk_of_itw Function.injective_id hF s s') n).symm
  have m1 : (-1 : T3) = (-1 : ℝ) • (1 : T3) := by rw [neg_smul, one_smul]
  have m2 : (1 : T3) = (1 : ℝ) • (1 : T3) := (one_smul _ _).symm
  have iv := sy_pair h hKD (sy_inv K W0 X)
  refine ⟨p1, mag_of_blk _ fun u hu s s' => ?_, col (sy_pair h hKD (sy_col K W0 X)).1,
    inv_of_itw (σ := -1) (σ' := -1) link_inv_bij.1 (fun _ => rfl) (fun _ => rfl) (by norm_num) ?_, p2,
    mag_of_blk _ fun u hu s s' => ?_, col (sy_pair h hKD (sy_col K W0 X)).2,
    inv_of_itw (σ := 1) (σ' := -1) pt_inv_bij.1 (fun _ => rfl) (fun _ => rfl) (by norm_num) ?_, p3,
    p5, p6, p7, n4.mulSummable, p9, p10, Lib.Resolvent.ext_lab ?_⟩
  · obtain ⟨v, rfl⟩ := coarse_of hu
    exact blk_of_itw (sok_link.bij _).1 (sy_pair h hKD (sy_mag K W0 X v)).1 s s'
  · rw [← m1]; exact iv.1
  · obtain ⟨v, rfl⟩ := coarse_of hu
    exact blk_of_itw (sok_pt.bij _).1 (sy_pair h hKD (sy_mag K W0 X v)).2 s s'
  · rw [← m1, ← m2]; exact iv.2
  · rw [n4.mul_lab, ← mJ_lab]
    exact congrArg LMat.m (J_mN (K := K) (X := X))

end YMFlow.M3.Proofs.Graphs

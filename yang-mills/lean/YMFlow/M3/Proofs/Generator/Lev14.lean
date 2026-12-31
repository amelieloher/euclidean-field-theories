module

public import YMFlow.M3.Proofs.Generator.Kz

/-!
# l.generator, helper: solutions at `t = 0` with values in the commutant of `ad_X`
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward YMFlow.M3

variable {N : ℕ} {T T' : Type}

/-- A projection onto the commutant of an antisymmetric matrix which respects the transposition. -/
theorem exists_pj (A : LieEnd N) (hA : A.transpose = -A) : ∃ P : LieEnd N →ₗ[ℝ] LieEnd N,
    (∀ Z, Commute (P Z) A) ∧ (∀ Z, Commute Z A → P Z = Z) ∧ ∀ Z, P Z.transpose = (P Z).transpose := by
  set V : Submodule ℝ (LieEnd N) := LinearMap.ker (LinearMap.mulRight ℝ A - LinearMap.mulLeft ℝ A) with hV
  have mV : ∀ Z, Z ∈ V ↔ Commute Z A := fun Z => by
    rw [hV, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, sub_eq_zero]; rfl
  have tV : ∀ Z : LieEnd N, Commute Z A → Commute Z.transpose A := fun Z h => by
    have h1 := congrArg Matrix.transpose h.eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hA, neg_mul, mul_neg, neg_inj] at h1
    exact h1.symm
  obtain ⟨p, hp⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have hp1 : ∀ Z, Commute Z A → (p Z : LieEnd N) = Z := fun Z h => by
    have := LinearMap.congr_fun hp ⟨Z, (mV Z).2 h⟩
    exact congrArg Subtype.val this
  set tr : LieEnd N →ₗ[ℝ] LieEnd N := (Matrix.transposeLinearEquiv (LieIdx N) (LieIdx N) ℝ ℝ).toLinearMap
  set p' : LieEnd N →ₗ[ℝ] LieEnd N := V.subtype ∘ₗ p
  have cp : ∀ Z, Commute (p' Z) A := fun Z => (mV _).1 (p Z).2
  refine ⟨(1 / 2 : ℝ) • (p' + tr ∘ₗ p' ∘ₗ tr), fun Z => ?_, fun Z h => ?_, fun Z => ?_⟩
  · show Commute ((1 / 2 : ℝ) • (p' Z + (p' Z.transpose).transpose)) A
    exact ((cp Z).add_left (tV _ (cp _))).smul_left _
  · show (1 / 2 : ℝ) • ((p Z : LieEnd N) + (p Z.transpose : LieEnd N).transpose) = Z
    rw [hp1 Z h, hp1 _ (tV Z h), Matrix.transpose_transpose, ← two_smul ℝ Z, smul_smul]; norm_num
  · show (1 / 2 : ℝ) • ((p Z.transpose : LieEnd N) + (p Z.transpose.transpose : LieEnd N).transpose) =
      ((1 / 2 : ℝ) • ((p Z : LieEnd N) + (p Z.transpose : LieEnd N).transpose)).transpose
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]

/-- A linear map on matrices applied to a family of functions. -/
def pj (P : LieEnd N →ₗ[ℝ] LieEnd N) (f : Fam N T T') : Fam N T T' :=
  fun τ τ' α β x => P (fun γ δ => f τ τ' γ δ x) α β

theorem pj_entry (P : LieEnd N →ₗ[ℝ] LieEnd N) (Z : LieEnd N) (α β : LieIdx N) :
    P Z α β = ∑ p : LieIdx N × LieIdx N, P (Matrix.single p.1 p.2 1) α β * Z p.1 p.2 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
  rw [map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [show Matrix.single γ δ (Z γ δ) = Z γ δ • Matrix.single γ δ (1 : ℝ) by rw [Matrix.smul_single, smul_eq_mul, mul_one],
    map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem pj_sym {ι : Type} {ℓ : ι → ℝ} {e : ℝ} {c : ℕ} {f : ι → Fam N T T'} (P : LieEnd N →ₗ[ℝ] LieEnd N)
    (h : SymF ℓ e c f) : SymF ℓ e c fun i => pj P (f i) := by
  have h1 := Sym.sum (ℓ := fun p : ι × T × T' × LieIdx N × LieIdx N => ℓ p.1) (e := e) (c := c) Finset.univ
    (F := fun (g : LieIdx N × LieIdx N) p x => P (Matrix.single g.1 g.2 1) p.2.2.2.1 p.2.2.2.2 * f p.1 p.2.1 p.2.2.1 g.1 g.2 x)
    fun g _ => (h.comp fun p : ι × T × T' × LieIdx N × LieIdx N => (p.1, p.2.1, p.2.2.1, g.1, g.2)).smul
      (A := ∑ q : LieIdx N × LieIdx N, |P (Matrix.single g.1 g.2 1) q.1 q.2|) fun p =>
      Finset.single_le_sum (f := fun q : LieIdx N × LieIdx N => |P (Matrix.single g.1 g.2 1) q.1 q.2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ p.2.2.2)
  convert h1 using 1
  funext p x
  exact pj_entry P _ _ _

theorem summable_pp {κ κ' κ'' : JSpace} {f : κ.Ty → κ'.Ty → LieEnd N} {g : κ'.Ty → κ''.Ty → LieEnd N} (hf : Gr κ κ' f)
    (hg : Lo κ' κ'' g) (s : κ.Ty) (s'' : κ''.Ty) : Summable fun s' => f s s' * g s' s'' := by
  have h := (nn_gl (b := 1) hf hg).mulSummable 0 0 s s''
  rw [z0_zero, z0_zero] at h
  exact Pi.summable.2 fun i => Pi.summable.2 fun j => h i j

/-- The projection of a product with a scalar kernel. -/
theorem pj_pp {κ κ' κ'' : JSpace} {f : κ.Ty → κ'.Ty → LieEnd N} {g : κ'.Ty → κ''.Ty → LieEnd N} (hf : Gr κ κ' f)
    (hg : Lo κ' κ'' g) (hs : ∀ s s', ∃ r : ℝ, g s s' = r • (1 : LieEnd N)) (P : LieEnd N →ₗ[ℝ] LieEnd N) :
    Lib.Resolvent.pp (fun s s' => P (f s s')) g = fun s s'' => P (Lib.Resolvent.pp f g s s'') := by
  funext s s''
  have h1 := (LinearMap.toContinuousLinearMap P).hasSum (summable_pp hf hg s s'').hasSum
  refine (h1.congr_fun fun s' => ?_).tsum_eq
  obtain ⟨r, hr⟩ := hs s' s''
  show P (f s s') * g s' s'' = P (f s s' * g s' s'')
  rw [hr, mul_smul_comm, mul_one, mul_smul_comm, mul_one, map_smul]

/-! ## The inversion -/

open YMFlow.Lib.Torus in
/-- The inversion of the links as a permutation. -/
def ivE : Link ℤ ≃ Link ℤ :=
  ⟨flipLink, flipLink, YMFlow.Lib.Resolvent.linkInv_linkInv, YMFlow.Lib.Resolvent.linkInv_linkInv⟩

/-- The kernel from links to points transported by the inversion. -/
def ivP (f : Pt ℤ → Link ℤ → LieEnd N) : Pt ℤ → Link ℤ → LieEnd N := fun x e => -f (-x) (ivE e)

/-- The kernel on links transported by the inversion. -/
def ivL (f : Link ℤ → Link ℤ → LieEnd N) : Link ℤ → Link ℤ → LieEnd N := fun e e' => f (ivE e) (ivE e')

theorem pp_ivP (f : Pt ℤ → Link ℤ → LieEnd N) (g : Link ℤ → Link ℤ → LieEnd N) : Lib.Resolvent.pp (ivP f) (ivL g) = ivP (Lib.Resolvent.pp f g) := by
  funext x e
  show ∑' e', -f (-x) (ivE e') * g (ivE e') (ivE e) = -∑' e', f (-x) e' * g e' (ivE e)
  rw [← tsum_neg, ← ivE.tsum_eq fun e' => -(f (-x) e' * g e' (ivE e))]
  exact tsum_congr fun e' => neg_mul _ _

theorem pp_ivD (f : Pt ℤ → Link ℤ → LieEnd N) : Lib.Resolvent.pp (DD0 N) (ivP f) = ivL (Lib.Resolvent.pp (DD0 N) f) := by
  funext e e'
  have h1 : (ivE e).1 = -e.tgt := YMFlow.Lib.Taylor.linkInv_fst e
  have h2 : (ivE e).tgt = -e.1 := YMFlow.Lib.Taylor.linkInv_tgt e
  show _ = Lib.Resolvent.pp (DD0 N) f (ivE e) (ivE e')
  rw [DD0_mul, DD0_mul, h1, h2]
  show -f (-e.tgt) (ivE e') - -f (-e.1) (ivE e') = _
  abel

/-- The odd part of a family after the projection. -/
def oP (P : LieEnd N →ₗ[ℝ] LieEnd N) (m : Fam N Unit Dir) : Fam N Unit Dir :=
  fun τ τ' α β x => 1 / 2 * (pj P m τ τ' α β x - pj P m τ τ' α β (-x))

theorem kk_oP (P : LieEnd N →ₗ[ℝ] LieEnd N) (m : Fam N Unit Dir) : kk lkP lkL (oP P m) =
    (1 / 2 : ℝ) • ((fun x e => P (kk lkP lkL m x e)) + ivP fun x e => P (kk lkP lkL m x e)) := by
  funext x e α β
  have h1 : lkP.pos (-x) - lkL.pos (ivE e) = -(lkP.pos x - lkL.pos e) := by
    rw [pos_P, pos_P, pos_L, pos_L, YMFlow.Lib.Misc.ptR_neg,
      show midpt (ivE e) = -midpt e from funext fun a => YMFlow.Lib.Taylor.midpt_linkInv e a]
    abel
  show 1 / 2 * (P _ α β - P _ α β) = 1 / 2 * (P (kk lkP lkL m x e) α β + -P (kk lkP lkL m (-x) (ivE e)) α β)
  rw [← sub_eq_add_neg]
  congr 2
  refine congrFun (congrFun (congrArg P (funext fun γ => funext fun δ => ?_)) α) β
  show _ = m () _ γ δ _
  rw [h1]; rfl

/-- The symmetrised solution solves the equation. -/
theorem pp_symm {f : Pt ℤ → Link ℤ → LieEnd N} {K0 : Link ℤ → Link ℤ → LieEnd N} (hf : Gr .coarseP .coarseL f)
    (hK : Lo .coarseL .coarseL K0) (iK : ivL K0 = K0) :
    Lib.Resolvent.pp ((1 / 2 : ℝ) • (f + ivP f)) K0 = (1 / 2 : ℝ) • (Lib.Resolvent.pp f K0 + ivP (Lib.Resolvent.pp f K0)) := by
  rw [← pp_ivP, iK]
  funext x e
  have s1 := summable_pp (κ := .coarseP) (κ' := .coarseL) (κ'' := .coarseL) hf hK x e
  have s2 : Summable fun e' => ivP f x e' * K0 e' e := by
    refine (ivE.summable_iff.2 (summable_pp (κ := .coarseP) (κ' := .coarseL) (κ'' := .coarseL) hf hK (-x) (ivE e))).neg.congr
      fun e' => ?_
    rw [show K0 e' e = ivL K0 e' e by rw [iK]]
    exact (neg_mul _ _).symm
  refine (((s1.hasSum.add s2.hasSum).const_smul (1 / 2 : ℝ)).congr_fun fun e' => ?_).tsum_eq
  show ((1 / 2 : ℝ) • (f x e' + ivP f x e')) * K0 e' e = _
  rw [smul_mul_assoc, add_mul]

/-- The symmetrisation of a solution. -/
theorem symm_sol {K0 : Link ℤ → Link ℤ → LieEnd N} {c : Fam N Dir Dir} {h m : Fam N Unit Dir}
    {P : LieEnd N →ₗ[ℝ] LieEnd N} {A : LieEnd N} (p1 : ∀ Z, Commute (P Z) A) (p2 : ∀ Z, Commute Z A → P Z = Z)
    (p3 : ∀ Z, P Z.transpose = (P Z).transpose) (lo : Lo .coarseL .coarseL K0)
    (hs : ∀ e e', ∃ r : ℝ, K0 e e' = r • (1 : LieEnd N)) (iK : ivL K0 = K0)
    (cc' : ∀ e e', Commute (kk lkL lkL c e e') A) (hc : ∀ x e, Commute (kk lkP lkL h x e) A)
    (ic : ivL (kk lkL lkL c) = kk lkL lkL c) (ih : ivP (kk lkP lkL h) = kk lkP lkL h)
    (gm : Gr .coarseP .coarseL (kk lkP lkL m)) (gp : Gr .coarseP .coarseL (kk lkP lkL (pj P m)))
    (h1 : Lib.Resolvent.pp (kk lkP lkL m) K0 = kk lkP lkL h)
    (h2 : Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) + aj (Lib.Resolvent.pp (DD0 N) (kk lkP lkL m)) = kk lkL lkL c) :
    Lib.Resolvent.pp (kk lkP lkL (oP P m)) K0 = kk lkP lkL h ∧
      Lib.Resolvent.pp (DD0 N) (kk lkP lkL (oP P m)) + aj (Lib.Resolvent.pp (DD0 N) (kk lkP lkL (oP P m))) = kk lkL lkL c ∧
      (∀ τ τ' x, Commute (Matrix.of fun α β => oP P m τ τ' α β x) A) ∧
      ivP (kk lkP lkL (oP P m)) = kk lkP lkL (oP P m) := by
  have q1 : Lib.Resolvent.pp (fun x e => P (kk lkP lkL m x e)) K0 = kk lkP lkL h := by
    rw [pj_pp (κ := .coarseP) (κ' := .coarseL) (κ'' := .coarseL) gm lo hs P, h1]
    funext x e; exact p2 _ (hc x e)
  have q2 : Lib.Resolvent.pp (DD0 N) (fun x e => P (kk lkP lkL m x e)) = fun e e' => P (Lib.Resolvent.pp (DD0 N) (kk lkP lkL m) e e') := by
    funext e e'; rw [DD0_mul, DD0_mul, map_sub]
  have q3 : Lib.Resolvent.pp (DD0 N) (fun x e => P (kk lkP lkL m x e)) + aj (Lib.Resolvent.pp (DD0 N) (fun x e => P (kk lkP lkL m x e))) =
      kk lkL lkL c := by
    rw [q2]
    funext e e'
    show P _ + (P _).transpose = _
    rw [← p3, ← map_add]
    exact (congrArg P (congrFun (congrFun h2 e) e')).trans (p2 _ (cc' e e'))
  set f : Pt ℤ → Link ℤ → LieEnd N := fun x e => P (kk lkP lkL m x e) with hf
  have q4 : Lib.Resolvent.pp (DD0 N) (kk lkP lkL (oP P m)) = (1 / 2 : ℝ) • (Lib.Resolvent.pp (DD0 N) f + ivL (Lib.Resolvent.pp (DD0 N) f)) := by
    rw [kk_oP, ← pp_ivD]
    funext e e'
    show _ = (1 / 2 : ℝ) • (Lib.Resolvent.pp (DD0 N) f e e' + Lib.Resolvent.pp (DD0 N) (ivP f) e e')
    rw [DD0_mul, DD0_mul, DD0_mul]
    show (1 / 2 : ℝ) • (f _ _ + ivP f _ _) - (1 / 2 : ℝ) • (f _ _ + ivP f _ _) = _
    rw [← smul_sub]; congr 1; abel
  refine ⟨?_, ?_, fun τ τ' x => ?_, ?_⟩
  · rw [kk_oP, ← hf, pp_symm (show Gr .coarseP .coarseL f from gp) lo iK, q1, ih, ← two_smul ℝ (kk lkP lkL h), smul_smul]; norm_num
  · rw [q4]
    have q5 : ivL (Lib.Resolvent.pp (DD0 N) f) + aj (ivL (Lib.Resolvent.pp (DD0 N) f)) = kk lkL lkL c := (congrArg ivL q3).trans ic
    have q6 : aj ((1 / 2 : ℝ) • (Lib.Resolvent.pp (DD0 N) f + ivL (Lib.Resolvent.pp (DD0 N) f))) =
        (1 / 2 : ℝ) • (aj (Lib.Resolvent.pp (DD0 N) f) + aj (ivL (Lib.Resolvent.pp (DD0 N) f))) := rfl
    rw [q6, ← smul_add, add_add_add_comm, q3, q5, ← two_smul ℝ (kk lkL lkL c), smul_smul]; norm_num
  · exact ((p1 _).sub_left (p1 _)).smul_left (1 / 2 : ℝ)
  · rw [kk_oP, ← hf]
    funext x e
    show -((1 / 2 : ℝ) • (f (-x) (ivE e) + -f (- -x) (ivE (ivE e)))) = (1 / 2 : ℝ) • (f x e + -f (-x) (ivE e))
    rw [neg_neg x, show ivE (ivE e) = e from YMFlow.Lib.Resolvent.linkInv_linkInv e, ← smul_neg]; congr 1; abel

/-- **The problem at `t = 0` with the symmetries**: the solution of `level0` with values in the commutant of `ad_X`
and odd under the inversion. -/
theorem level0c {ι : Type} {ℓ : ι → ℝ} {cc : ℕ} {eh : ℝ} {G c : ι → Fam N Dir Dir} {n h : ι → Fam N Unit Dir}
    {K0 : Link ℤ → Link ℤ → LieEnd N} (hℓ : ∀ i, 1 / 2 ≤ ℓ i) (hk : KK K0) (sG : SymF ℓ (-2) cc G)
    (sn : SymF ℓ (-3) cc n) (sc : SymF ℓ (eh + 1) cc c) (sh : SymF ℓ eh cc h) (he : eh = -5 ∨ eh = -3 ∨ eh = -1)
    (gk : ∀ i, Lib.Resolvent.pp (DD0 N) (kk lkP lkL (n i)) + Lib.Resolvent.pp (kk lkL lkL (G i)) K0 = id0 N (Link ℤ))
    (nd : ∀ i, Lib.Resolvent.pp (kk lkP lkL (n i)) (DD0 N) = id0 N (Pt ℤ))
    (ck : ∀ i, Lib.Resolvent.pp (kk lkL lkL (c i)) K0 = Lib.Resolvent.pp (DD0 N) (kk lkP lkL (h i)))
    (hd : ∀ i, Lib.Resolvent.pp (kk lkP lkL (h i)) (DD0 N) = 0) (gs : ∀ i, aj (kk lkL lkL (G i)) = kk lkL lkL (G i))
    (cs : ∀ i, aj (kk lkL lkL (c i)) = kk lkL lkL (c i))
    (hs : ∀ e e', ∃ r : ℝ, K0 e e' = r • (1 : LieEnd N)) (iK : ivL K0 = K0) {A : LieEnd N} (hA : A.transpose = -A)
    (cc' : ∀ i e e', Commute (kk lkL lkL (c i) e e') A) (hc : ∀ i x e, Commute (kk lkP lkL (h i) x e) A)
    (ic : ∀ i, ivL (kk lkL lkL (c i)) = kk lkL lkL (c i)) (ih : ∀ i, ivP (kk lkP lkL (h i)) = kk lkP lkL (h i)) :
    ∃ (m : ι → Fam N Unit Dir) (c' : ℕ), SymF ℓ (eh + 2) c' m ∧ ∀ i, Lib.Resolvent.pp (kk lkP lkL (m i)) K0 = kk lkP lkL (h i) ∧
      Lib.Resolvent.pp (DD0 N) (kk lkP lkL (m i)) + aj (Lib.Resolvent.pp (DD0 N) (kk lkP lkL (m i))) = kk lkL lkL (c i) ∧
      (∀ τ τ' x, Commute (Matrix.of fun α β => m i τ τ' α β x) A) ∧ ivP (kk lkP lkL (m i)) = kk lkP lkL (m i) := by
  obtain ⟨m, c', sm, hm⟩ := level0 hℓ hk sG sn sc sh he gk nd ck hd gs cs
  obtain ⟨P, p1, p2, p3⟩ := exists_pj A hA
  have sp := pj_sym P sm
  refine ⟨fun i => oP P (m i), c', ?_, fun i => ?_⟩
  · have h1 := (sp.sub sp.refl).smul (a := fun _ => 1 / 2) (A := 1 / 2) fun _ => by rw [abs_of_pos (by norm_num)]
    exact h1
  obtain ⟨h1, h2⟩ := hm i
  have gm : Gr .coarseP .coarseL (kk lkP lkL (m i)) := gr_kk (κ := .coarseP) (κ' := .coarseL) lkP lkL site_P site_L (hℓ i)
    (sm.comp fun p : Unit × Dir × LieIdx N × LieIdx N => (i, p))
  have gp : Gr .coarseP .coarseL (kk lkP lkL (pj P (m i))) := gr_kk (κ := .coarseP) (κ' := .coarseL) lkP lkL site_P site_L (hℓ i)
    (sp.comp fun p : Unit × Dir × LieIdx N × LieIdx N => (i, p))
  exact symm_sol p1 p2 p3 hk.lo hs iK (cc' i) (hc i) (ic i) (ih i) gm gp h1 h2

end YMFlow.M3.Proofs.Generator

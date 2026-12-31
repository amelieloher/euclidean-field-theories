module

public import YMFlow.M3.Statements.Frames
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Ward.PI1
public import YMFlow.Lib.Ward.PH1
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Torus.Torus05
public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Series.RAE1

/-!
# l.annulus, helper: the colour contraction of one configuration of the cubic graph (B:970-972)

For the links `e` of the first vertex, `f` of the second and the three lines `G_b` from `e_b` to `f_b`,
`Σ_{α,β} Φ'''_e(u_α)Φ'''_f(u_β)Π_b (G_b)_{α_bβ_b}` (vertices at the basis vectors, `transDerivW`) equals
`Σ_{q,r} Φ'''(e)(u_q)Φ'''(f)(u_r)Π_b (L_b)_{q_br_b}` with the vertices composed with the transports to their centres
(`Phi3`) and the lines in the frames of the centres `L_b = e^{U_b·D⁽¹⁾}e^{U'_b·D⁽²⁾}Fr_b(x)` (x.lineframe (ii)),
`U_b = m_b - y`, `U'_b = m'_b - y'`, `x = y - y'`; the factor `Υ(y,y')` which remains is removed by the invariance of
the vertices under `exp(r ad_X)` (`YMFlow.Lib.Ward.transDerivW_rot`). First at each `t` (finite sums), then for the
coefficients (`T3`).
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

/-! ## Functions of three Lie algebra elements which expand in the basis -/

/-- `T` is multilinear, in the form `T(M u_r) = Σ_{r'} Π_i M_{r'_ir_i} T(u_{r'})`. -/
def Expands (T : (Fin 3 → Lie N) → ℝ) : Prop :=
  ∀ (M : Fin 3 → LieEnd N) (r : Fin 3 → LieIdx N),
    T (fun i => matAct (M i) (lieBasis N (r i))) =
      ∑ r' : Fin 3 → LieIdx N, (∏ i, M i (r' i) (r i)) * T (fun i => lieBasis N (r' i))

lemma expands_transDerivW {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ)
    (es : Fin 3 → Link ℤ) : Expands (transDerivW W X t es) :=
  fun M r => YMFlow.Lib.Taylor.transDerivW_matAct W X t es M r

lemma sum_pi_prod {κ : Type} [Fintype κ] [DecidableEq κ] (f : Fin 3 → κ → ℝ) :
    ∑ x : Fin 3 → κ, ∏ i, f i (x i) = ∏ i, ∑ j, f i j :=
  (Fintype.prod_sum f).symm

lemma Expands.comp {T : (Fin 3 → Lie N) → ℝ} (hT : Expands T) (A : Fin 3 → LieEnd N) :
    Expands (fun Y => T (fun i => matAct (A i) (Y i))) := by
  intro M r
  simp only [← YMFlow.Lib.SUChart.matAct_mul]
  rw [hT (fun i => A i * M i) r]
  simp only [hT A, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r'' _ => ?_
  simp only [Matrix.mul_apply]
  rw [← sum_pi_prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => mul_comm _ _

/-- The basis expansion read backwards: `Σ_r Π_i M_{r_iq_i} T(u_r) = T(M u_q)`. -/
lemma Expands.sum {T : (Fin 3 → Lie N) → ℝ} (hT : Expands T) (M : Fin 3 → LieEnd N) (q : Fin 3 → LieIdx N) :
    ∑ r : Fin 3 → LieIdx N, (∏ i, M i (r i) (q i)) * T (fun i => lieBasis N (r i)) =
      T (fun i => matAct (M i) (lieBasis N (q i))) := (hT M q).symm

/-! ## The contraction at one `t` -/

lemma kernel_contract {κ : Type} [Fintype κ] [DecidableEq κ] (A B C : Fin 3 → Matrix κ κ ℝ) (r r' : Fin 3 → κ) :
    ∑ α : Fin 3 → κ, ∑ β : Fin 3 → κ,
        (∏ i, B i (r i) (α i)) * (∏ i, C i (r' i) (β i)) * ∏ b, A b (α b) (β b) =
      ∏ b, (B b * A b * (C b)ᵀ) (r b) (r' b) := by
  have e : ∀ b, (B b * A b * (C b)ᵀ) (r b) (r' b) = ∑ a, ∑ c, B b (r b) a * A b a c * C b (r' b) c := fun b => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [e]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

/-- **Contraction**: `Σ_{α,β} P(B u_α)P'(C u_β)Π_b A_{α_bβ_b} = Σ_{r,r'} P(u_r)P'(u_{r'})Π_b(BACᵀ)_{r_br'_b}`. -/
lemma contract {P P' : (Fin 3 → Lie N) → ℝ} (hP : Expands P) (hP' : Expands P') (A B C : Fin 3 → LieEnd N) :
    ∑ α : Fin 3 → LieIdx N, ∑ β : Fin 3 → LieIdx N,
        P (fun b => matAct (B b) (lieBasis N (α b))) * P' (fun b => matAct (C b) (lieBasis N (β b))) *
          ∏ b, A b (α b) (β b) =
      ∑ r : Fin 3 → LieIdx N, ∑ r' : Fin 3 → LieIdx N,
        P (fun b => lieBasis N (r b)) * P' (fun b => lieBasis N (r' b)) *
          ∏ b, (B b * A b * (C b)ᵀ) (r b) (r' b) := by
  have h : ∀ α β : Fin 3 → LieIdx N,
      P (fun b => matAct (B b) (lieBasis N (α b))) * P' (fun b => matAct (C b) (lieBasis N (β b))) *
          ∏ b, A b (α b) (β b) =
        ∑ r : Fin 3 → LieIdx N, ∑ r' : Fin 3 → LieIdx N,
          (∏ i, B i (r i) (α i)) * (∏ i, C i (r' i) (β i)) * (∏ b, A b (α b) (β b)) *
            (P (fun b => lieBasis N (r b)) * P' (fun b => lieBasis N (r' b))) := fun α β => by
    rw [hP B, hP' C, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ => ?_
    ring
  simp only [h]
  rw [YMFlow.Lib.Series.sum_comm22]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  rw [← kernel_contract A B C r r', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

/-- **Removal of a rotation**: if `P(V·) = P`, then `Σ_{r,r'} P(u_r)P'(u_{r'})Π_b(VD_b)_{r_br'_b} =
Σ_{q,r'} P(u_q)P'(u_{r'})Π_b(D_b)_{q_br'_b}`. -/
lemma remove_rot {P P' : (Fin 3 → Lie N) → ℝ} (hP : Expands P) (V : LieEnd N)
    (hV : ∀ Y : Fin 3 → Lie N, P (fun b => matAct V (Y b)) = P Y) (D : Fin 3 → LieEnd N) :
    ∑ r : Fin 3 → LieIdx N, ∑ r' : Fin 3 → LieIdx N,
        P (fun b => lieBasis N (r b)) * P' (fun b => lieBasis N (r' b)) * ∏ b, (V * D b) (r b) (r' b) =
      ∑ q : Fin 3 → LieIdx N, ∑ r' : Fin 3 → LieIdx N,
        P (fun b => lieBasis N (q b)) * P' (fun b => lieBasis N (r' b)) * ∏ b, D b (q b) (r' b) := by
  have e : ∀ r r' : Fin 3 → LieIdx N, P (fun b => lieBasis N (r b)) * P' (fun b => lieBasis N (r' b)) *
      ∏ b, (V * D b) (r b) (r' b) = ∑ q : Fin 3 → LieIdx N,
        (∏ i, V (r i) (q i)) * P (fun b => lieBasis N (r b)) *
          (P' (fun b => lieBasis N (r' b)) * ∏ b, D b (q b) (r' b)) := fun r r' => by
    simp only [Matrix.mul_apply]
    rw [← sum_pi_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp only [e]
  calc _ = ∑ r : Fin 3 → LieIdx N, ∑ q : Fin 3 → LieIdx N, ∑ r' : Fin 3 → LieIdx N,
          (∏ i, V (r i) (q i)) * P (fun b => lieBasis N (r b)) *
            (P' (fun b => lieBasis N (r' b)) * ∏ b, D b (q b) (r' b)) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ r' : Fin 3 → LieIdx N,
          (∏ i, V (r i) (q i)) * P (fun b => lieBasis N (r b)) *
            (P' (fun b => lieBasis N (r' b)) * ∏ b, D b (q b) (r' b)) := Finset.sum_comm
    _ = ∑ q : Fin 3 → LieIdx N, ∑ r' : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N,
          (∏ i, V (r i) (q i)) * P (fun b => lieBasis N (r b)) *
            (P' (fun b => lieBasis N (r' b)) * ∏ b, D b (q b) (r' b)) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r' _ => ?_
      have h := hP.sum (fun _ => V) q
      rw [hV (fun b => lieBasis N (q b))] at h
      rw [← Finset.sum_mul, h]
      ring

/-! ## The vertices composed with the transports -/

section Vertex

open YMFlow.Lib.SUChart (Ex matAct_mul matAct_one commute_Ex Upsilon_eq_Ex)

variable {c : ℝ} {Cj : ℕ → ℝ}

lemma expands_Phi3 (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e : Fin 3 → Link ℤ) :
    Expands (Phi3 W X t e) :=
  (expands_transDerivW W X t e).comp fun b => Upsilon X t (midpt (e b)) (centre3 e)

/-- `Φ'''` is invariant under `exp(r ad_X)` on all slots. -/
lemma Phi3_rot (W : LocalTerms N c Cj) (X : Lie N) (t r : ℝ) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) :
    Phi3 W X t e (fun b => matAct (Ex X r) (Y b)) = Phi3 W X t e Y := by
  rw [YMFlow.Lib.Ward.Phi3_eq, YMFlow.Lib.Ward.Phi3_eq]
  have h : ∀ b, matAct (Upsilon X t (midpt (e b)) (centre3 e)) (matAct (Ex X r) (Y b)) =
      matAct (Ex X r) (matAct (Upsilon X t (midpt (e b)) (centre3 e)) (Y b)) := fun b => by
    rw [← matAct_mul, ← matAct_mul, Upsilon_eq_Ex, (commute_Ex X _ r).eq]
  simp only [h]
  exact YMFlow.Lib.Ward.transDerivW_rot W X t r e _

/-- The vertex at the basis vectors is `Φ'''` at the vectors transported back to the centre. -/
lemma transDerivW_eq_Phi3 (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e : Fin 3 → Link ℤ)
    (α : Fin 3 → LieIdx N) :
    transDerivW W X t e (fun b => lieBasis N (α b)) =
      Phi3 W X t e (fun b => matAct (Upsilon X t (centre3 e) (midpt (e b))) (lieBasis N (α b))) := by
  rw [YMFlow.Lib.Ward.Phi3_eq]
  simp only [← matAct_mul, YMFlow.Lib.Misc.Upsilon_mul_symm, matAct_one]

end Vertex

/-! ## One configuration of the cubic graph at one `t` -/

section Config

open YMFlow.Lib.SUChart (Ex matAct_mul matAct_one Upsilon_eq_Ex)

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- The transport phase of a line in the frames of the centres: `e^{u·D⁽¹⁾}e^{u'·D⁽²⁾}F(x) =
exp(φ𝔷)F(x + u - u')`, `φ = -½(u·x^⊥ + u'·(x+u)^⊥)`. -/
def phase (x u u' : Dir → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (LineFrame.dot4 u (perpV x) + LineFrame.dot4 u' (perpV (x + u)))

lemma shift_eq (X : Lie N) (t : ℝ) (u u' : Dir → ℝ) (F : (Dir → ℝ) → LieEnd N) (x : Dir → ℝ) :
    LineFrame.shift1 X t u (LineFrame.shift2 X t u' F) x =
      NormedSpace.exp ((phase x u u') • zfrak X t) * F (x + u - u') := by
  have h : ∀ a b : ℝ, (NormedSpace.exp (a • zfrak X t) : LieEnd N) * NormedSpace.exp (b • zfrak X t) =
      NormedSpace.exp ((a + b) • zfrak X t) := fun a b => by
    have e := YMFlow.Lib.SUChart.ex_add (adMat X) (a * t) (b * t)
    simp only [YMFlow.Lib.SUChart.ex] at e
    simp only [zfrak, smul_smul]
    rw [add_mul, e]
  unfold LineFrame.shift1 LineFrame.shift2 phase
  rw [← mul_assoc, h]
  congr 3
  ring

/-- **One configuration at one `t`** (B:970-972): the colour sum of the cubic graph with the lines `A_b` from
`e_b` to `f_b` (`A_b = Υ(m_b,m'_b)Fr_b`, `Fr_b` commuting with `ad_X`) is the contraction of the vertices
composed with the transports with the lines in the frames of the centres. -/
lemma config_t (hLF : M3.LineFrame.Stmt N) (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e f : Fin 3 → Link ℤ)
    (Fr : Fin 3 → LieEnd N) (hFr : ∀ b, Commute (adMat X) (Fr b)) :
    ∑ α : Fin 3 → LieIdx N, ∑ β : Fin 3 → LieIdx N,
        transDerivW W X t e (fun b => lieBasis N (α b)) * transDerivW W X t f (fun b => lieBasis N (β b)) *
          ∏ b, (Upsilon X t (midpt (e b)) (midpt (f b)) * Fr b) (α b) (β b) =
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N,
        Phi3 W X t e (fun b => lieBasis N (q b)) * Phi3 W X t f (fun b => lieBasis N (r b)) *
          ∏ b, (NormedSpace.exp ((phase (centre3 e - centre3 f) (midpt (e b) - centre3 e)
            (midpt (f b) - centre3 f)) • zfrak X t) * Fr b) (q b) (r b) := by
  simp only [transDerivW_eq_Phi3]
  rw [contract (expands_Phi3 W X t e) (expands_Phi3 W X t f)]
  have hL : ∀ b, Upsilon X t (centre3 e) (midpt (e b)) * (Upsilon X t (midpt (e b)) (midpt (f b)) * Fr b) *
      (Upsilon X t (centre3 f) (midpt (f b)))ᵀ = Upsilon X t (centre3 e) (centre3 f) *
        (NormedSpace.exp ((phase (centre3 e - centre3 f) (midpt (e b) - centre3 e)
          (midpt (f b) - centre3 f)) • zfrak X t) * Fr b) := fun b => by
    rw [YMFlow.Lib.Misc.Upsilon_transpose]
    have h := hLF.2.1 X t (fun _ => Fr b) (fun _ => hFr b) (centre3 e) (centre3 f) (midpt (e b) - centre3 e)
      (midpt (f b) - centre3 f)
    rw [shift_eq] at h
    simp only [add_sub_cancel] at h
    exact h
  simp only [hL]
  rw [Upsilon_eq_Ex]
  exact remove_rot (expands_Phi3 W X t e) _ (Phi3_rot W X t _ e) _

end Config

/-! ## One configuration, coefficients in `t` -/

section T3

open YMFlow.Lib.Ward (T3 tT tT_mul tT_sum)
open YMFlow.Lib.SUChart (Ex matAct_mul Upsilon_eq_Ex commute_adMat_Ex)

variable {c : ℝ} {Cj : ℕ → ℝ}

lemma tT_prod3 {f : Fin 3 → ℝ → ℝ} (hf : ∀ b, ContDiff ℝ 2 (f b)) :
    tT (fun t => ∏ b, f b t) = ∏ b, tT (f b) := by
  simp only [Fin.prod_univ_three]
  rw [tT_mul ((hf 0).mul (hf 1)).contDiffAt (hf 2).contDiffAt, tT_mul (hf 0).contDiffAt (hf 1).contDiffAt]

lemma tT_fsum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) :
    tT (fun t => ∑ i, f i t) = ∑ i, tT (f i) :=
  tT_sum Finset.univ f fun i => (hf i).contDiffAt

lemma tT_dsum {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → κ → ℝ → ℝ} (hF : ∀ a b, ContDiff ℝ 2 (F a b)) :
    ∑ a, ∑ b, tT (F a b) = tT (fun t => ∑ a, ∑ b, F a b t) := by
  rw [tT_fsum fun a => ContDiff.sum fun b _ => hF a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tT_fsum (hF a)]

lemma cd_transDerivW (W : LocalTerms N c Cj) (X : Lie N) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) :
    ContDiff ℝ 2 (fun t => transDerivW W X t e Y) :=
  YMFlow.Lib.Ward.contDiff_transDerivW W X (m := 2) e Y 2

lemma cd_Phi3 (W : LocalTerms N c Cj) (X : Lie N) (e : Fin 3 → Link ℤ) (q : Fin 3 → LieIdx N) :
    ContDiff ℝ 2 (fun t => Phi3 W X t e (fun b => lieBasis N (q b))) := by
  have h : (fun t => Phi3 W X t e (fun b => lieBasis N (q b))) = fun t =>
      ∑ r : Fin 3 → LieIdx N, (∏ i, Upsilon X t (midpt (e i)) (centre3 e) (r i) (q i)) *
        transDerivW W X t e (fun i => lieBasis N (r i)) := funext fun t =>
    expands_transDerivW W X t e (fun b => Upsilon X t (midpt (e b)) (centre3 e)) q
  rw [h]
  exact ContDiff.sum fun r _ => (contDiff_prod fun i _ => YMFlow.Lib.Ward.contDiff_Ups X _ _ _ _).mul
    (cd_transDerivW W X e _)

lemma cd_expz (X : Lie N) (φ : ℝ) (γ δ : LieIdx N) :
    ContDiff ℝ 2 (fun t => (NormedSpace.exp (φ • zfrak X t) : LieEnd N) γ δ) := by
  have h : (fun t => (NormedSpace.exp (φ • zfrak X t) : LieEnd N) γ δ) =
      fun t => YMFlow.Lib.SUChart.ex (adMat X) (φ * t) γ δ := funext fun t => by
    simp only [YMFlow.Lib.SUChart.ex, zfrak, smul_smul]
  rw [h]
  exact YMFlow.Lib.Taylor.contDiff_ex_entry _ _ _ _

lemma commute_frame (X : Lie N) (G : TKer N (Link ℤ) (Link ℤ)) (hG : G.CommColourX X) (t : ℝ)
    (e f : Link ℤ) : Commute (adMat X) (G.frame X linkSites linkSites t e f) := by
  unfold TKer.frame
  refine Commute.mul_right ?_ (YMFlow.Lib.Torus.commute_eval hG t e f).symm
  rw [Upsilon_eq_Ex]
  exact commute_adMat_Ex X _

/-- **One configuration, coefficients in `t`**: the colour sum of the product of the five power series of the
cubic graph (vertices at the basis vectors, the lines `G_b` from `e_b` to `f_b`) in `ℝ[t]/(t³)`, as the
contraction of the coefficients of `Φ'''` with those of the lines in the frames of the centres. -/
lemma config_T3 (hLF : M3.LineFrame.Stmt N) (W : LocalTerms N c Cj) (X : Lie N) (e f : Fin 3 → Link ℤ)
    (G : Fin 3 → TKer N (Link ℤ) (Link ℤ)) (hG : ∀ b, (G b).CommColourX X) :
    ∑ α : Fin 3 → LieIdx N, ∑ β : Fin 3 → LieIdx N,
        T3.mk (phiVert W X (fun k => (e k, α k))) * T3.mk (phiVert W X (fun k => (f k, β k))) *
          ∏ b, T3.mk (fun n => G b n (e b) (f b) (α b) (β b)) =
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N,
        tT (fun t => Phi3 W X t e (fun b => lieBasis N (q b))) *
          tT (fun t => Phi3 W X t f (fun b => lieBasis N (r b))) *
          ∏ b, ∑ γ, tT (fun t => (NormedSpace.exp ((phase (centre3 e - centre3 f) (midpt (e b) - centre3 e)
              (midpt (f b) - centre3 f)) • zfrak X t) : LieEnd N) (q b) γ) *
            tT (fun t => (G b).frame X linkSites linkSites t (e b) (f b) γ (r b)) := by
  have hv : ∀ (g : Fin 3 → Link ℤ) (α : Fin 3 → LieIdx N),
      T3.mk (phiVert W X (fun k => (g k, α k))) = tT (fun t => transDerivW W X t g (fun b => lieBasis N (α b))) :=
    fun g α => T3.ext fun n => rfl
  have hl : ∀ b (α β : Fin 3 → LieIdx N), T3.mk (fun n => G b n (e b) (f b) (α b) (β b)) =
      tT (fun t => (Upsilon X t (midpt (e b)) (midpt (f b)) *
        (G b).frame X linkSites linkSites t (e b) (f b)) (α b) (β b)) := fun b α β => by
    rw [← YMFlow.Lib.Ward.tT_eval]
    congr 1
    funext t
    rw [YMFlow.Lib.SUChart.eval_eq_frame X linkSites linkSites]
    rfl
  have cdl : ∀ b (α β : Fin 3 → LieIdx N), ContDiff ℝ 2 (fun t => (Upsilon X t (midpt (e b)) (midpt (f b)) *
      (G b).frame X linkSites linkSites t (e b) (f b)) (α b) (β b)) := fun b α β => by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun γ _ => (YMFlow.Lib.Ward.contDiff_Ups X _ _ _ _).mul
      (YMFlow.Lib.Ward.contDiff_frame X linkSites linkSites (G b) _ _ _ _)
  simp only [hv, hl]
  -- the left side is `tT` of the left side of `config_t`
  have eL : ∀ α β : Fin 3 → LieIdx N, tT (fun t => transDerivW W X t e (fun b => lieBasis N (α b))) *
      tT (fun t => transDerivW W X t f (fun b => lieBasis N (β b))) *
      ∏ b, tT (fun t => (Upsilon X t (midpt (e b)) (midpt (f b)) *
        (G b).frame X linkSites linkSites t (e b) (f b)) (α b) (β b)) =
      tT (fun t => transDerivW W X t e (fun b => lieBasis N (α b)) *
        transDerivW W X t f (fun b => lieBasis N (β b)) * ∏ b, (Upsilon X t (midpt (e b)) (midpt (f b)) *
          (G b).frame X linkSites linkSites t (e b) (f b)) (α b) (β b)) := fun α β => by
    rw [tT_mul ((cd_transDerivW W X e _).mul (cd_transDerivW W X f _)).contDiffAt
      (contDiff_prod fun b _ => cdl b α β).contDiffAt,
      tT_mul (cd_transDerivW W X e _).contDiffAt (cd_transDerivW W X f _).contDiffAt,
      tT_prod3 fun b => cdl b α β]
  simp only [eL]
  rw [tT_dsum fun α β => ((cd_transDerivW W X e _).mul (cd_transDerivW W X f _)).mul
    (contDiff_prod fun b _ => cdl b α β)]
  rw [show (fun t => ∑ α : Fin 3 → LieIdx N, ∑ β : Fin 3 → LieIdx N,
      transDerivW W X t e (fun b => lieBasis N (α b)) * transDerivW W X t f (fun b => lieBasis N (β b)) *
        ∏ b, (Upsilon X t (midpt (e b)) (midpt (f b)) * (G b).frame X linkSites linkSites t (e b) (f b))
          (α b) (β b)) = _ from funext fun t =>
      config_t hLF W X t e f (fun b => (G b).frame X linkSites linkSites t (e b) (f b))
        fun b => commute_frame X (G b) (hG b) t (e b) (f b)]
  -- the right side
  have cdE : ∀ b (q r : Fin 3 → LieIdx N) γ, ContDiff ℝ 2 (fun t => (NormedSpace.exp
      ((phase (centre3 e - centre3 f) (midpt (e b) - centre3 e) (midpt (f b) - centre3 f)) • zfrak X t) :
        LieEnd N) (q b) γ * (G b).frame X linkSites linkSites t (e b) (f b) γ (r b)) := fun b q r γ =>
    (cd_expz X _ _ _).mul (YMFlow.Lib.Ward.contDiff_frame X linkSites linkSites (G b) _ _ _ _)
  have cdP : ∀ q r : Fin 3 → LieIdx N, ContDiff ℝ 2 (fun t => ∏ b, (NormedSpace.exp
      ((phase (centre3 e - centre3 f) (midpt (e b) - centre3 e) (midpt (f b) - centre3 f)) • zfrak X t) *
        (G b).frame X linkSites linkSites t (e b) (f b)) (q b) (r b)) := fun q r => by
    simp only [Matrix.mul_apply]
    exact contDiff_prod fun b _ => ContDiff.sum fun γ _ => cdE b q r γ
  rw [tT_fsum fun q => ContDiff.sum fun r _ => ((cd_Phi3 W X e q).mul (cd_Phi3 W X f r)).mul (cdP q r)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tT_fsum fun r => ((cd_Phi3 W X e q).mul (cd_Phi3 W X f r)).mul (cdP q r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tT_mul ((cd_Phi3 W X e q).mul (cd_Phi3 W X f r)).contDiffAt (cdP q r).contDiffAt,
    tT_mul (cd_Phi3 W X e q).contDiffAt (cd_Phi3 W X f r).contDiffAt]
  congr 1
  simp only [Matrix.mul_apply]
  rw [tT_prod3 fun b => ContDiff.sum fun γ _ => cdE b q r γ]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [tT_fsum fun γ => cdE b q r γ]
  refine Finset.sum_congr rfl fun γ _ => ?_
  exact tT_mul (cd_expz X _ _ _).contDiffAt (YMFlow.Lib.Ward.contDiff_frame X linkSites linkSites (G b) _ _ _ _).contDiffAt

end T3

end YMFlow.M3.Proofs.Annulus

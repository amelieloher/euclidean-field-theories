module

public import YMFlow.M3.Proofs.Compare.Ker
public import YMFlow.M3.Proofs.Compare.Wts
public import YMFlow.M3.Proofs.Compare.Asm
public import YMFlow.M3.Proofs.Compare.Pis

/-!
# l.compare: the commutators with the cutoff as composed lines

`χ_R(𝒟ℳ) - 𝒟(χ_Rℳ)` has the entries `Σ_x (χ_R(e-z) - χ_R(x-z)) 𝒟(e,x)ℳ(x,z)`, a line `kap` with the weight `thA` (`kap_comm`,
`comm_D`, `comm_K`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-- A line of polynomial growth as a matrix. -/
theorem gg_lin {m : TKer N JSite JSite} (hm : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => m) :
    GG (wJ b) (wJ b) fun x y => lin m ![x, y] := by
  obtain ⟨C, hC, K, hP⟩ := pg_line (ι := Fin 2) hm (fun _ => zero_le_one) 0 1
  refine ⟨K, C, hC, fun x y => ?_⟩
  have h := hP () ![x, y]
  simp only [mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have ex := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos x.1)
  have ey := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos y.1)
  have e : wt (jointSiteSites b) ![x, y] = enorm4 ((jointSiteSites b).pos x.1) + enorm4 ((jointSiteSites b).pos y.1) := by
    rw [wt, Fin.sum_univ_two]; rfl
  rw [e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ K
  show _ ≤ (1 + enorm4 ((jointSiteSites b).pos x.1)) * (1 + enorm4 ((jointSiteSites b).pos y.1))
  nlinarith

/-- The sums of a decaying kernel with a line. -/
theorem nn_lin (hb : 0 < b) {X : Lie N} {J : (Fin 2 → JSlot N) → T3} (h : VOk X (jointSiteSites b) fun _ : Unit => J) {m : TKer N JSite JSite}
    (hm : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => m) (e z : JSlot N) :
    Summable fun x => n3 (J ![e, x]) * n3 (lin m ![x, z]) :=
  nn_ll_gg (isWt_J hb) (isWt_J hb) (isWt_J hb) (ed_of_vok hb h).ll (gg_lin hm) e z

section Fub

variable {X : Lie N} {J₁ J₂ : (Fin 2 → JSlot N) → T3} {m m' : TKer N JSite JSite}

/-- **The composed line with a weight which does not depend on the middle site.** -/
theorem kap_fub (hb : 0 < b) (h₁ : VOk X (jointSiteSites b) fun _ : Unit => J₁) (h₂ : VOk X (jointSiteSites b) fun _ : Unit => J₂)
    (hm : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => m) {th : JSite → JSite → JSite → JSite → ℝ}
    (hth : ∀ e x y y' z, th e x y z = th e x y' z) {B : ℝ}
    (hB : ∀ e x y z, |th e x y z| ≤ B * (1 + enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x)))
    (hm' : ∀ x z, ∑' y, J₂ ![x, y] * lin m ![y, z] = lin m' ![x, z]) (e z : JSlot N) :
    (Sm fun x : JSlot N => th e.1 x.1 x.1 z.1 • (J₁ ![e, x] * lin m' ![x, z])) ∧
      kap th J₁ J₂ m e z = ∑' x : JSlot N, th e.1 x.1 x.1 z.1 • (J₁ ![e, x] * lin m' ![x, z]) := by
  have h := sm_fub (sm_kap hb h₁ h₂ hm hB e z)
  have e1 : ∀ x : JSlot N, ∑' y : JSlot N, th e.1 x.1 y.1 z.1 • (J₁ ![e, x] * J₂ ![x, y] * lin m ![y, z]) =
      th e.1 x.1 x.1 z.1 • (J₁ ![e, x] * lin m' ![x, z]) := fun x => by
    have s1 : Sm fun y : JSlot N => J₂ ![x, y] * lin m ![y, z] := Sm.of_le (nn_lin hb h₂ hm x z) fun _ => n3_mul_le _ _
    rw [← hm' x z, smul_T3, ← mul_assoc, ← s1.summable.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [hth e.1 x.1 y.1 x.1 z.1, smul_T3]
    ring
  simp only [e1] at h
  exact ⟨h.1, h.2.symm⟩

/-- The identity as the second kernel. -/
theorem idK_sum (m : TKer N JSite JSite) (x z : JSlot N) : ∑' y, idK ![x, y] * lin m ![y, z] = lin m ![x, z] := by
  rw [tsum_eq_single x fun y hy => ?_]
  · rw [idK_eq (s := ![x, x]) rfl, one_mul]
  · rw [idK_ne (s := ![x, y]) fun q => hy q.symm, zero_mul]

variable {χ : ℝ → ℝ}

/-- **The line with the weight `thA` is a commutator with the cutoff.** -/
theorem kap_comm (hb : 0 < b) (hχ : IsCutoff χ) (h₁ : VOk X (jointSiteSites b) fun _ : Unit => J₁)
    (h₂ : VOk X (jointSiteSites b) fun _ : Unit => J₂)
    (hm : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => m)
    (km' : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => m')
    (hm' : ∀ x z, ∑' y, J₂ ![x, y] * lin m ![y, z] = lin m' ![x, z]) (R : ℝ) (e z : JSlot N) :
    kap (thA b χ R) J₁ J₂ m e z = chiR χ R ((jointSiteSites b).pos e.1 - (jointSiteSites b).pos z.1) • (∑' x, J₁ ![e, x] * lin m' ![x, z]) -
      ∑' x : JSlot N, J₁ ![e, x] * (chiR χ R ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos z.1) • lin m' ![x, z]) := by
  obtain ⟨B, hB⟩ := thA_bdd (b := b) hχ R
  rw [(kap_fub hb h₁ h₂ hm (fun _ _ _ _ _ => rfl) hB hm' e z).2]
  have s1 : Sm fun x : JSlot N => J₁ ![e, x] * lin m' ![x, z] := Sm.of_le (nn_lin hb h₁ km' e z) fun _ => n3_mul_le _ _
  have s2 : Sm fun x : JSlot N => J₁ ![e, x] * (chiR χ R ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos z.1) • lin m' ![x, z]) := by
    refine Sm.of_le (nn_lin hb h₁ km' e z) fun x => (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (n3_nonneg _))
    rw [n3_smul]
    exact mul_le_of_le_one_left (n3_nonneg _) (YMFlow.Lib.Misc.chiR_abs hχ R _)
  rw [← s1.summable.tsum_const_smul, ← (s1.summable.const_smul _).tsum_sub s2.summable]
  refine tsum_congr fun x => ?_
  simp only [thA]
  rw [sub_smul, smul_T3 _ (lin m' ![x, z]), smul_T3, smul_T3]
  ring

end Fub

/-! ## The lines as matrices -/

theorem lin_sG_emb (G : TKer N JLink JLink) (x y : JSlot N) : lin (sG G) ![x, y] = emb Sum.inl Sum.inl G x y := by
  rcases x with ⟨x | x, α⟩ <;> rcases y with ⟨y | y, β⟩
  · exact (emb_at Sum.inl_injective Sum.inl_injective G x α y β).symm
  · exact (emb_off_r G _ (by rintro ⟨s, hs⟩; exact Sum.inl_ne_inr hs)).symm
  · exact (emb_off_l G (by rintro ⟨s, hs⟩; exact Sum.inl_ne_inr hs) _).symm
  · exact (emb_off_l G (by rintro ⟨s, hs⟩; exact Sum.inl_ne_inr hs) _).symm

theorem lin_sN_emb (Nk : TKer N (Pt ℤ) JLink) (x y : JSlot N) : lin (sN Nk) ![x, y] = emb Sum.inr Sum.inl Nk x y := by
  rcases x with ⟨x | x, α⟩ <;> rcases y with ⟨y | y, β⟩
  · exact (emb_off_l Nk (by rintro ⟨s, hs⟩; exact Sum.inr_ne_inl hs) _).symm
  · exact (emb_off_l Nk (by rintro ⟨s, hs⟩; exact Sum.inr_ne_inl hs) _).symm
  · exact (emb_at Sum.inr_injective Sum.inl_injective Nk x α y β).symm
  · exact (emb_off_r Nk _ (by rintro ⟨s, hs⟩; exact Sum.inl_ne_inr hs)).symm

section DK

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)

theorem dK_emb (x y : JSlot N) : vD K.b X 0 ![x, y] = emb Sum.inl Sum.inr (jointDker K.b X (l := 0) ![]) x y := by
  rcases x with ⟨x | x, α⟩ <;> rcases y with ⟨y | y, β⟩
  · rw [emb_off_r _ _ (by rintro ⟨s, hs⟩; exact Sum.inr_ne_inl hs)]
    by_contra h
    obtain ⟨k, φ, i, e⟩ := vD_ne X h
    exact Sum.inl_ne_inr (congrArg Prod.fst (congrFun e 1))
  · rw [emb_at Sum.inl_injective Sum.inr_injective]
    have e : (![(.inl x, α), (.inr y, β)] : Fin (0 + 2) → JSlot N) =
        Fin.cons (.inl x, α) (Fin.cons (.inr y, β) fun r => (.inl ((![] : Fin 0 → JLab N) r).1, ((![] : Fin 0 → JLab N) r).2)) :=
      funext fun r => by fin_cases r <;> rfl
    exact (congrArg (vD K.b X 0) e).trans (T3.ext fun n => jointDVert_cons (b := K.b) (X := X) x y α β ![] n)
  · rw [emb_off_l _ (by rintro ⟨s, hs⟩; exact Sum.inl_ne_inr hs)]
    by_contra h
    obtain ⟨k, φ, i, e⟩ := vD_ne X h
    exact Sum.inr_ne_inl (congrArg Prod.fst (congrFun e 0))
  · rw [emb_off_l _ (by rintro ⟨s, hs⟩; exact Sum.inl_ne_inr hs)]
    by_contra h
    obtain ⟨k, φ, i, e⟩ := vD_ne X h
    exact Sum.inr_ne_inl (congrArg Prod.fst (congrFun e 0))

theorem kK_emb (x y : JSlot N) : vP K X W0 1 ![x, y] = emb Sum.inl Sum.inl (jointKker K W0 X) x y := by
  by_cases h : ∃ i : Fin (1 + 1) → JLab N, (![x, y] : Fin (1 + 1) → JSlot N) = fun r => (.inl (i r).1, (i r).2)
  · obtain ⟨i, hi⟩ := h
    have hx : x = (.inl (i 0).1, (i 0).2) := congrFun hi 0
    have hy : y = (.inl (i 1).1, (i 1).2) := congrFun hi 1
    rw [hi, vP_links, hx, hy, emb_at Sum.inl_injective Sum.inl_injective]
    have e2 : i = ![((i 0).1, (i 0).2), ((i 1).1, (i 1).2)] := funext fun r => by fin_cases r <;> rfl
    exact congrArg (fun i => T3.mk (jointPhiVert K W0 X i)) e2
  · rw [not_not.1 fun h' => h (vP_ne K X W0 h')]
    refine not_not.1 fun h' => h ?_
    have hx : ∃ s, Sum.inl s = x.1 := by_contra fun q => h' (emb_off_l _ q _).symm
    have hy : ∃ s, Sum.inl s = y.1 := by_contra fun q => h' (emb_off_r _ _ q).symm
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    refine ⟨![(s, x.2), (s', y.2)], funext fun r => ?_⟩
    fin_cases r
    · exact Prod.ext hs.symm rfl
    · exact Prod.ext hs'.symm rfl

end DK

end YMFlow.M3.Proofs.Compare

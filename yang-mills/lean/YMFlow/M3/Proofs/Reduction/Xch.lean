module

public import YMFlow.M3.Proofs.Reduction.Cx2

/-!
# l.reduction, helper: the exchange of the cell label

`xch`: for a family `Θ(p,q,r)` (`p` a field label, `q` a label of the second kind, `r` the other labels) whose
colour-summed density at the sites is invariant under the translations, the sum with `p` in the cell equals the sum
with `q` in the cell (`lab_swap` of l.ward).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

section Gen

variable {A Fs Gs I : Type} [Fintype I] {C C0 D D0 : Type} [Fintype C] [Fintype C0] [Fintype D] [Fintype D0]
  [AddCommGroup A] {sh : A → Fs → Fs} {sg : A → Gs → Gs} {cell : C → Fs × I} {c0 : C0 → Fs} {e : C ≃ C0 × I}
  {gcell : D → Gs × I} {d0 : D0 → Gs} {e' : D ≃ D0 × I} {Rest Sites Col : Type} [Fintype Col]

/-- **The exchange of the cell label.** -/
theorem xch (hc : Lib.Ward.IsCell C0 sh cell c0 e) (hd : Lib.Ward.IsCell D0 sg gcell d0 e') (hsh : ∀ u s, sh (-u) (sh u s) = s)
    (hsg : ∀ u s, sg (-u) (sg u s) = s) (er : Rest ≃ Sites × Col) (shR : A → Sites → Sites)
    (hbR : ∀ u, Function.Bijective (shR u)) (Θ : Fs × I → Gs × I → Rest → Lib.Ward.T3)
    (s1 : ∀ p, Lib.Ward.Sm fun x : (Gs × I) × Rest => Θ p x.1 x.2) (s2 : ∀ q, Lib.Ward.Sm fun x : (Fs × I) × Rest => Θ x.1 q x.2)
    (hinv : ∀ u s s' σ, ∑ x : I × I × Col, Θ (sh u s, x.1) (sg u s', x.2.1) (er.symm (shR u σ, x.2.2)) =
      ∑ x : I × I × Col, Θ (s, x.1) (s', x.2.1) (er.symm (σ, x.2.2))) :
    ∑ c, ∑' x : (Gs × I) × Rest, Θ (cell c) x.1 x.2 = ∑ d, ∑' x : (Fs × I) × Rest, Θ x.1 (gcell d) x.2 := by
  have k := Lib.Ward.lab_swap hc hd hsh hsg (f := fun p q => ∑' r, Θ p q r) (fun u s s' =>
      inv_of_col er (shR u) (hbR u) (fun a b r => Θ (s, a) (s', b) r) (fun a b r => Θ (sh u s, a) (sg u s', b) r)
        (fun a b => (s1 (s, a)).fst (s', b)) (fun a b => (s1 (sh u s, a)).fst (sg u s', b)) (hinv u s s'))
    (fun p => (s1 p).iter) fun q => (s2 q).iter
  simp only [fun c => (s1 (cell c)).tsum_prod, fun d => (s2 (gcell d)).tsum_prod]
  exact k

end Gen

section Lab

variable {S1 S2 S3 S4 I : Type}

/-- Two labels as two sites and two colours. -/
def lab2E (S1 S2 I : Type) : (S1 × I) × (S2 × I) ≃ (S1 × S2) × (I × I) := Equiv.prodProdProdComm S1 I S2 I

/-- Four labels as four sites and four colours. -/
def lab4E (S1 S2 S3 S4 I : Type) :
    (S1 × I) × (S2 × I) × (S3 × I) × (S4 × I) ≃ (S1 × S2 × S3 × S4) × (I × I × I × I) :=
  ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (lab2E S3 S4 I))).trans
    (((Equiv.refl _).prodCongr (Equiv.prodProdProdComm S2 I (S3 × S4) (I × I))).trans
      (Equiv.prodProdProdComm S1 I (S2 × S3 × S4) (I × I × I)))

theorem lab2E_symm (s : S1 × S2) (c : I × I) : (lab2E S1 S2 I).symm (s, c) = ((s.1, c.1), (s.2, c.2)) := rfl

theorem lab4E_symm (s : S1 × S2 × S3 × S4) (c : I × I × I × I) :
    (lab4E S1 S2 S3 S4 I).symm (s, c) = ((s.1, c.1), (s.2.1, c.2.1), (s.2.2.1, c.2.2.1), (s.2.2.2, c.2.2.2)) := rfl

theorem bij_prod2 {f : S1 → S1} {g : S2 → S2} (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective fun s : S1 × S2 => (f s.1, g s.2) :=
  (Equiv.prodCongr (Equiv.ofBijective _ hf) (Equiv.ofBijective _ hg)).bijective

theorem bij_prod4 {f1 : S1 → S1} {f2 : S2 → S2} {f3 : S3 → S3} {f4 : S4 → S4} (h1 : Function.Bijective f1)
    (h2 : Function.Bijective f2) (h3 : Function.Bijective f3) (h4 : Function.Bijective f4) :
    Function.Bijective fun s : S1 × S2 × S3 × S4 => (f1 s.1, f2 s.2.1, f3 s.2.2.1, f4 s.2.2.2) :=
  bij_prod2 h1 (bij_prod2 h2 (bij_prod2 h3 h4))

end Lab

end YMFlow.M3.Proofs.Reduction

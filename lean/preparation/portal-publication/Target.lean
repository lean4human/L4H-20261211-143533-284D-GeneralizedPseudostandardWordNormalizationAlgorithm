import Mathlib

def wishpool_target_prop : Prop :=
  let LetterImageCode := ℕ × List ℕ
  let encode : ∀ {d : ℕ}, Fin d → (Fin d → Fin d) → LetterImageCode :=
    fun {d} a σ => (a.val, List.ofFn (fun b : Fin d => (σ b).val))
  let antimorphism : ∀ {d : ℕ}, (Fin d → Fin d) → List (Fin d) → List (Fin d) :=
    fun {d} σ w => (w.map σ).reverse
  let wordPrefix : ∀ {d : ℕ}, (ℕ → Fin d) → ℕ → List (Fin d) :=
    fun {d} u m => List.ofFn (fun i : Fin m => u i.val)
  let isClosure :
      ∀ {d : ℕ}, (Fin d → Fin d) → List (Fin d) → List (Fin d) → Prop :=
    fun {_} σ x z =>
      x <+: z ∧ antimorphism σ z = z ∧
        ∀ y, x <+: y → antimorphism σ y = y → z.length ≤ y.length
  let generates :
      ∀ {d : ℕ}, (ℕ → Fin d) → (ℕ → Fin d → Fin d) →
        (ℕ → Fin d) → (ℕ → List (Fin d)) → Prop :=
    fun {_} δ σ u W =>
      W 0 = [] ∧
        (∀ n, isClosure (σ (n + 1)) (W n ++ [δ (n + 1)]) (W (n + 1))) ∧
        ∀ n, W n = wordPrefix u (W n).length
  let isNormalized : ∀ {d : ℕ}, (ℕ → Fin d) → (ℕ → List (Fin d)) → Prop :=
    fun {d} u W =>
      ∀ m,
        (∃ σ : Fin d → Fin d,
          Function.Involutive σ ∧ antimorphism σ (wordPrefix u m) = wordPrefix u m) →
          ∃ n, W n = wordPrefix u m
  ∃ query : ℕ × ℕ × List LetterImageCode → Option LetterImageCode,
    Computable query ∧
    ∀ (d : ℕ) (δ : ℕ → Fin d) (σ : ℕ → Fin d → Fin d)
      (u : ℕ → Fin d) (W : ℕ → List (Fin d)),
      (∀ n, Function.Involutive (σ n)) →
      generates δ σ u W →
      ∃ (outputLetter : ℕ → Fin d) (outputInvolution : ℕ → Fin d → Fin d)
        (outputStage : ℕ → List (Fin d)),
        (∀ n, Function.Involutive (outputInvolution n)) ∧
        generates outputLetter outputInvolution u outputStage ∧
        isNormalized u outputStage ∧
        ∀ n,
          let read (k : ℕ) :=
            query (d, n + 1, List.ofFn (fun i : Fin k =>
              encode (δ (i.val + 1)) (σ (i.val + 1))))
          ∃ k, read k = some (encode (outputLetter (n + 1)) (outputInvolution (n + 1))) ∧
            ∀ j < k, read j = none

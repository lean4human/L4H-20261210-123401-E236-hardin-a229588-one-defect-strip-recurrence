# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s recurrence for one-defect three-colour strips (OEIS A229588)

## Original statement

    For each $n\ge 1$, let $a(n)$ count the $3\times n$ arrays with entries in $\{0,1,2\}$ having exactly one defect on the horizontal and antidiagonal bonds. A bond is defective if its endpoints have the same colour. Read the array row by row from left to right, starting at the top row. The colours that occur must first appear in the order $0,1,2$.
    
    Is the following recurrence valid for every integer $n\ge 7$? Interpret the right-hand side in $\mathbb{Z}$.
    
    $$
    a(n)=10a(n-1)-29a(n-2)+20a(n-3)-4a(n-4).
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229588 (entry dated 26 September 2013). OEIS A229588, FORMULA, first line (“Empirical”), for n>6. The sequence definition is in NAME and the offset is in OFFSET.

## Definitions and assumptions

    Use rows $i=0,1,2$ and columns $j=0,\ldots,n-1$. The horizontal bonds join $(i,j)$ to $(i,j+1)$. The antidiagonal bonds join $(i+1,j)$ to $(i,j+1)$. Include each such bond once when both cells lie in the array. A defect is a bond with equal endpoint colours. Read the cells row by row from left to right and the rows from top to bottom. For every cell of colour $c$, each colour $b<c$ must already have appeared. A colour may be absent.
